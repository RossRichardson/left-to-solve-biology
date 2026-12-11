// Unary-normalized variant of the packed outgoing replay. Choose coordinate
// complements on the forest of unary rows to make every unary literal positive.
// Thus an all-negative row true at zero has at least two inputs.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using Word = std::uint64_t;
using Clock = std::chrono::steady_clock;
constexpr int pow3(int n) { return n ? 3*pow3(n-1) : 1; }
int count(unsigned n) { return __builtin_popcount(n); }
int first(unsigned n) { return __builtin_ctz(n); }

template<int B>
struct Mask {
    static constexpr int words = (B+63)/64;
    std::array<Word,words> w{};
    static Mask full() {
        Mask result;
        result.w.fill(~Word(0));
        if constexpr (B%64) result.w.back() = (Word(1)<<(B%64))-1;
        return result;
    }
    void set(int i) { w[i/64] |= Word(1)<<(i%64); }
    bool test(int i) const { return (w[i/64]>>(i%64))&1; }
    bool any() const { for (auto x:w) if (x) return true; return false; }
    int size() const { int n=0; for (auto x:w) n+=__builtin_popcountll(x); return n; }
    bool intersects(const Mask& b) const {
        for (int i=0;i<words;++i) if (w[i]&b.w[i]) return true;
        return false;
    }
    int intersectionSize(const Mask& b) const {
        int n=0;
        for (int i=0;i<words;++i) n+=__builtin_popcountll(w[i]&b.w[i]);
        return n;
    }
    Mask operator&(const Mask& b) const { Mask r=*this; r&=b; return r; }
    Mask operator|(const Mask& b) const { Mask r=*this; r|=b; return r; }
    void operator&=(const Mask& b) { for(int i=0;i<words;++i) w[i]&=b.w[i]; }
    void operator|=(const Mask& b) { for(int i=0;i<words;++i) w[i]|=b.w[i]; }
    void remove(const Mask& b) { for(int i=0;i<words;++i) w[i]&=~b.w[i]; }
    struct Iter {
        const Mask* owner;
        int index;
        Word pending;
        void nextWord() {
            while (!pending && index<words-1) pending=owner->w[++index];
            if (!pending) index=words;
        }
        int operator*() const { return index*64+__builtin_ctzll(pending); }
        void operator++() { pending&=pending-1; nextWord(); }
        bool operator!=(const Iter& b) const { return index!=b.index; }
    };
    Iter begin() const { Iter it{this,0,w[0]}; it.nextWord(); return it; }
    Iter end() const { return {this,words,0}; }
};

template<int N>
class Search {
    static constexpr int S=1<<N, Choices=pow3(N-1)-1;
    using States=Mask<S>;
    using Domain=Mask<Choices>;
    struct Row {
        unsigned p=0, q=0;
        States agree;
        std::array<States,N> pos{},neg{};
    };
    struct Pair { States p,q; };
    using Domains=std::array<Domain,N>;
    struct Paths {
        unsigned negativeSources=0,positiveSources=0,unaryTargets=0;
        int witnessCount=0;
        std::array<States,2*N> witnesses{};
        std::array<std::array<Pair,N>,N> local{};
        std::array<unsigned,N> global{};
    };
    using Groups=std::vector<unsigned>;
    Domains negativeUnary{};
    using Table=std::array<std::array<Domain,S>,N>;
    std::array<std::array<Row,Choices>,N> rows{};
    Table misses{},agrees{};
    std::array<States,N> half{};
    // Direct-mapped bounded caches. Check the full state mask on every hit;
    // a collision only discards cached work.
    struct CachedDomain {
        bool valid=false;
        States key{};
        Domain possible{};
    };
    static constexpr int cacheSize=1024;
    using WitnessCache=std::array<CachedDomain,cacheSize>;
    std::array<std::array<WitnessCache,2>,N> witnessCache{};
    // Union each subset of four neighboring states in advance. Every
    // bit means exactly the same row exclusion as in the one-state table.
    using PackedExclusions=std::array<std::array<Domain,16>,S/4>;
    std::array<std::array<PackedExclusions,N>,N> noPos{},noNeg{};
    std::array<std::array<Domain,N>,N> depends{},unary{},positive{},negative{};
    Domains unaryRows{};
    std::array<int,N> chosen{};
    // finish() never recurses. The per-call valid bitset controls access to
    // this reusable scratch space, avoiding a large zero-fill at each leaf.
    std::array<Pair,Choices> back{};
    std::uint64_t nodes=0,tails=0;
    Clock::time_point start=Clock::now();
    // Use one parity-state reachability check from each start; an odd return
    // is equivalent to an odd signed closed walk, hence a negative cycle.
    void auditSurvivor() const {
        std::array<unsigned,S> values{};
        for(int x=0;x<S;++x) {
            for(int i=0;i<N;++i) {
                const Row& row=rows[i][chosen[i]];
                if ((unsigned(x)&row.p)==row.p && !(unsigned(x)&row.q)) values[x]|=1u<<i;
            }
            if (values[x]==unsigned(x)) throw std::runtime_error("survivor contains a fixed point");
        }
        for(int x=0;x<S;++x) for(int startVertex=0;startVertex<N;++startVertex) {
            unsigned seen=1u<<(2*startVertex), pending=seen;
            while (pending) {
                int current=first(pending); pending&=pending-1;
                int source=current/2, parity=current%2;
                unsigned diff=values[x]^values[x^(1<<source)];
                while (diff) {
                    int target=first(diff); diff&=diff-1;
                    int negative=((values[x]>>target)^(x>>source))&1;
                    int next=2*target+(parity^negative);
                    if (next==2*startVertex+1) throw std::runtime_error("survivor contains a negative local cycle");
                    unsigned flag=1u<<next;
                    if (!(seen&flag)) { seen|=flag; pending|=flag; }
                }
            }
        }
        for(int i=0;i<N;++i)
            std::cerr<<"row "<<i<<" positive "<<rows[i][chosen[i]].p<<" negative "<<rows[i][chosen[i]].q<<'\n';
        throw std::runtime_error("definition-level counterexample confirmed; enumeration stopped");
    }
    void makeTables() {
        for(int target=0;target<N;++target)
            for(int x=0;x<S;++x) if(x&(1<<target)) half[target].set(x);
        for(int v=0;v<N;++v) for(int option=0;option<Choices;++option) {
            Row& row=rows[v][option];
            int digits=option+1;
            for(int j=N-1;j>=0;--j) if(j!=v) {
                int literal=digits%3; digits/=3;
                if(literal==1) row.p|=1u<<j;
                if(literal==2) row.q|=1u<<j;
            }
            unsigned inputs=row.p|row.q;
            if(!row.p && count(row.q)==1) negativeUnary[v].set(option);
            for(int j=0;j<N;++j) if(inputs&(1u<<j)) {
                depends[v][j].set(option);
                if(count(inputs)==1) { unary[v][j].set(option); unaryRows[v].set(option); }
                if(row.p&(1u<<j)) positive[v][j].set(option);
                else negative[v][j].set(option);
            }
            for(unsigned x=0;x<S;++x) {
                unsigned unsatisfied=(row.p&~x)|(row.q&x);
                bool value=!unsatisfied;
                if(value==bool(x&(1u<<v))) { row.agree.set(x); agrees[v][x].set(option); }
                else misses[v][x].set(option);
                // An input is locally active if all literals except it agree.
                if(count(unsatisfied)>1) continue;
                unsigned active=unsatisfied?unsatisfied:inputs;
                while(active) {
                    int j=first(active); active&=active-1;
                    if(row.p&(1u<<j)) { row.pos[j].set(x); noPos[v][j][x/4][1u<<(x%4)].set(option); }
                    else { row.neg[j].set(x); noNeg[v][j][x/4][1u<<(x%4)].set(option); }
                }
            }
        }
        for(auto* table : {&noPos,&noNeg}) {
            for(auto& target : *table) for(auto& source : target) for(auto& group : source) {
                for(unsigned pattern=1;pattern<16;++pattern) {
                    unsigned rest=pattern&(pattern-1);
                    if(rest) group[pattern]=group[rest]|group[pattern^rest];
                }
            }
        }
    }
    static void exclude(Domain& d,const PackedExclusions& table,const States& states) {
        for(int i=0;i<States::words;++i) {
            Word pending=states.w[i];
            while(pending) {
                unsigned shift=__builtin_ctzll(pending)&~3u;
                unsigned pattern=(pending>>shift)&15u;
                d.remove(table[i*16+shift/4][pattern]);
                pending^=Word(pattern)<<shift;
            }
        }
    }
    const Domain& possible(int target,bool wrong,const States& states) {
        Word hash=1469598103934665603ull;
        for(Word w:states.w) { hash^=w; hash*=1099511628211ull; hash^=hash>>32; }
        auto& slot=witnessCache[target][int(wrong)][hash%cacheSize];
        if(slot.valid && slot.key.w==states.w) return slot.possible;
        Domain excluded=Domain::full();
        for(int x:states) {
            excluded&=(wrong?agrees[target][x]:misses[target][x]);
            if(!excluded.any()) break;
        }
        slot.valid=true;
        slot.key=states;
        slot.possible=Domain::full();
        slot.possible.remove(excluded);
        return slot.possible;
    }
    bool filterSoleWitnesses(unsigned remaining,const States& alive,Domains& domains,const Paths& paths) {
        for(int target=0;target<N;++target) if(remaining&(1u<<target)) {
            auto& d=domains[target];
            for(int i=0;i<paths.witnessCount;++i) {
                d&=possible(target,false,paths.witnesses[i]);
                if(!d.any()) return false;
            }
            States off=alive;
            off.remove(half[target]);
            d&=possible(target,true,off);
            d&=possible(target,true,alive&half[target]);
            if(!d.any()) return false;
        }
        return true;
    }
    static bool ordered(unsigned mask,unsigned group) {
        bool zero=false;
        while(group) {
            unsigned bit=group&(-group); group-=bit;
            if(mask&bit) { if(zero) return false; }
            else zero=true;
        }
        return true;
    }
    Pair extending(int source,int target,int option,const Paths& paths) const {
        const Row& r=rows[target][option];
        Pair out{r.pos[source],r.neg[source]};
        for(int j=0;j<N;++j) {
            const Pair& prev=paths.local[source][j];
            out.p|=(r.pos[j]&prev.p)|(r.neg[j]&prev.q);
            out.q|=(r.neg[j]&prev.p)|(r.pos[j]&prev.q);
        }
        return out;
    }
    void finish(int v,int u,const States& alive,const Domains& d,const Paths& paths) {
        Domain cached;
        for(int option:d[v]) {
            Domain covers=d[u];
            const Row& row=rows[v][option];
            unsigned needNegative=((1u<<N)-1)&~(paths.negativeSources|row.q);
            unsigned unaryTargets=paths.unaryTargets|(count(row.p|row.q)==1?(1u<<v):0);
            unsigned positiveSources=paths.positiveSources|row.p;
            unsigned needPositive=unaryTargets&~positiveSources;
            for(int source=0;source<N;++source) {
                if(needNegative&(1u<<source)) covers&=negative[u][source];
                if(needPositive&(1u<<source)) covers&=positive[u][source];
            }
            if(!(positiveSources&(1u<<u))) covers.remove(unaryRows[u]);
            if(!covers.any()) continue;
            States todo=alive&rows[v][option].agree;
            for(int x:todo) { covers&=misses[u][x]; if(!covers.any()) break; }
            if(!covers.any()) continue;
            ++tails;
            Pair out=extending(u,v,option,paths);
            for(int other:covers) {
                if(!cached.test(other)) { back[other]=extending(v,u,other,paths); cached.set(other); }
                if(!out.p.intersects(back[other].q) && !out.q.intersects(back[other].p)) {
                    chosen[v]=option; chosen[u]=other; auditSurvivor();
                }
            }
        }
    }
    void descend(int v,int option,unsigned remaining,const States& alive,const Domains& domains,
                 const Paths& paths,const Groups& groups={},int extra=0) {
        chosen[v]=option;
        const Row& r=rows[v][option];
        unsigned inputs=r.p|r.q, vbit=1u<<v, reachable=vbit|paths.global[v];
        Domains nextD=domains;
        Paths nextPaths=paths;
        for(int i=0;i<paths.witnessCount;++i) {
            nextPaths.witnesses[i]&=r.agree;
            if(!nextPaths.witnesses[i].any()) return;
        }
        States wrongHere=alive;
        wrongHere.remove(r.agree);
        States off=wrongHere;
        off.remove(half[v]);
        States on=wrongHere&half[v];
        if(!on.any()||!off.any()) return;
        nextPaths.witnesses[nextPaths.witnessCount++]=on;
        nextPaths.witnesses[nextPaths.witnessCount++]=off;
        nextPaths.negativeSources|=r.q;
        nextPaths.positiveSources|=r.p;
        if(count(inputs)==1) nextPaths.unaryTargets|=vbit;
        for(int u=0;u<N;++u) if(remaining&(1u<<u)) {
            unsigned ubit=1u<<u;
            Domain& d=nextD[u];
            if(inputs&ubit) d.remove(count(inputs)==1?depends[u][v]:unary[u][v]);
            if((paths.global[u]|ubit)&r.p) {
                unsigned added=reachable&~paths.global[u];
                while(added) { int j=first(added); added&=added-1; d.remove(positive[u][j]); }
                nextPaths.global[u]|=reachable;
            }
            if(!d.any()) return;
            Pair through{r.pos[u],r.neg[u]};
            unsigned fixedInputs=inputs&~remaining;
            while(fixedInputs) {
                int j=first(fixedInputs); fixedInputs&=fixedInputs-1;
                const Pair& prior=paths.local[u][j];
                through.p|=(r.pos[j]&prior.p)|(r.neg[j]&prior.q);
                through.q|=(r.pos[j]&prior.q)|(r.neg[j]&prior.p);
            }
            if(!through.p.any()&&!through.q.any()) continue;
            exclude(d,noNeg[u][v],through.p);
            exclude(d,noPos[u][v],through.q);
            if(!d.any()) return;
            nextPaths.local[u][v]=through;
            for(int w=0;w<N;++w) {
                const Pair& dest=paths.local[v][w];
                if(!dest.p.any()&&!dest.q.any()) continue;
                States plus=(through.p&dest.p)|(through.q&dest.q);
                States minus=(through.p&dest.q)|(through.q&dest.p);
                plus.remove(paths.local[u][w].p);
                minus.remove(paths.local[u][w].q);
                exclude(d,noNeg[u][w],plus);
                exclude(d,noPos[u][w],minus);
                if(!d.any()) return;
                nextPaths.local[u][w].p|=plus;
                nextPaths.local[u][w].q|=minus;
            }
        }
        States nextAlive=alive&r.agree;
        if(extra && count(remaining)>2) {
            Groups refined;
            for(unsigned group:groups) for(unsigned mask:{r.p,r.q,~inputs}) {
                unsigned next=group&~vbit&mask;
                if(next) refined.push_back(next);
            }
            symmetric(refined,remaining,nextAlive,nextD,nextPaths,extra-1);
        } else search(remaining,nextAlive,nextD,nextPaths);
    }
    void symmetric(const Groups& groups,unsigned remaining,const States& alive,Domains& domains,
                   const Paths& paths,int extra) {
        if(!filterSoleWitnesses(remaining,alive,domains,paths)) return;
        int best=std::numeric_limits<int>::max(),state=-1;
        for(int x:alive) {
            bool invariant=true;
            for(unsigned g:groups) if((x&g)!=0 && (x&g)!=g) { invariant=false; break; }
            if(!invariant) continue;
            int score=0;
            for(unsigned g:groups) { int v=first(g); score+=domains[v].intersectionSize(misses[v][x]); }
            if(!score) return;
            if(score<best) { best=score; state=x; }
        }
        if(state<0) { search(remaining,alive,domains,paths); return; }
        for(unsigned group:groups) {
            int v=first(group);
            unsigned rest=remaining&~(1u<<v);
            Domain selected=domains[v]&misses[v][state];
            for(int option:selected) {
                const Row& row=rows[v][option];
                bool canonical=true;
                for(unsigned g:groups) {
                    g&=rest;
                    if(!ordered(row.p,g)||!ordered(row.q,g&~row.p)) { canonical=false; break; }
                }
                if(canonical) descend(v,option,rest,alive,domains,paths,groups,extra);
            }
            for(int i=0;i<N;++i) if(group&(1u<<i)) {
                domains[i].remove(misses[i][state]);
                if(!domains[i].any()) return;
            }
        }
    }
    void branch(int v,const Domain& mask,unsigned remaining,const States& alive,
                const Domains& domains,const Paths& paths) {
        for(int option:mask) descend(v,option,remaining&~(1u<<v),alive,domains,paths);
    }
    // Return false if a required outgoing sign has no support; force the
    // unique supporting row when exactly one target can still provide it.
    bool propagateOutgoing(unsigned remaining,Domains& d,const Paths& paths,bool& changed) const {
        const unsigned all=(1u<<N)-1;
        for(bool needPositive : {false,true}) {
            const auto& required=needPositive?positive:negative;
            unsigned missing=needPositive?(paths.unaryTargets&~paths.positiveSources):(all&~paths.negativeSources);
            while(missing) {
                int source=first(missing); missing&=missing-1;
                int supporting=-1;
                for(int target=0;target<N;++target) if((remaining&(1u<<target)) &&
                        d[target].intersects(required[target][source])) {
                    if(supporting>=0) { supporting=-2; break; }
                    supporting=target;
                }
                if(supporting==-1) return false;
                if(supporting>=0) {
                    Domain allowed=d[supporting]&required[supporting][source];
                    if(allowed.w!=d[supporting].w) { d[supporting]=allowed; changed=true; }
                }
            }
        }
        for(int source=0;source<N;++source) if(remaining&(1u<<source)) {
            if((paths.positiveSources&(1u<<source)) || !d[source].intersects(unaryRows[source])) continue;
            bool supported=false;
            for(int target=0;target<N;++target) if((remaining&(1u<<target)) &&
                    d[target].intersects(positive[target][source])) { supported=true; break; }
            if(!supported) {
                d[source].remove(unaryRows[source]);
                if(!d[source].any()) return false;
                changed=true;
            }
        }
        return true;
    }
    void search(unsigned remaining,const States& alive,Domains& domains,const Paths& paths) {
        ++nodes;
        if(!filterSoleWitnesses(remaining,alive,domains,paths)) return;
        if constexpr(N==9) {
            if ((nodes & ((1ull<<24)-1))==0)
                std::cerr<<"progress "<<nodes<<" nodes, "<<tails<<" tails, "
                         <<std::chrono::duration<double>(Clock::now()-start).count()<<"s"<<std::endl;
        }
        bool changed=true;
        while(changed) {
            changed=false;
            if(!propagateOutgoing(remaining,domains,paths,changed)) return;
            for(int x:alive) {
                int single=-1;
                for(int v=0;v<N;++v) if((remaining&(1u<<v))&&domains[v].intersects(misses[v][x])) {
                    if(single>=0) { single=-2; break; }
                    single=v;
                }
                if(single==-1) return;
                if(single>=0) {
                    Domain restricted=domains[single]&misses[single][x];
                    if(restricted.w!=domains[single].w) { domains[single]=restricted; changed=true; }
                }
            }
        }
        int vertex=-1,score=std::numeric_limits<int>::max();
        for(int v=0;v<N;++v) if(remaining&(1u<<v)) {
            int sz=domains[v].size();
            if(sz<score) { vertex=v; score=sz; }
        }
        if(count(remaining)==2) { finish(vertex,first(remaining&~(1u<<vertex)),alive,domains,paths); return; }
        int split=-1;
        if(score>1) for(int x:alive) {
            int sum=0;
            for(int v=0;v<N && sum<score;++v) if(remaining&(1u<<v)) sum+=domains[v].intersectionSize(misses[v][x]);
            if(sum<score) { split=x; score=sum; if(score<=2) break; }
        }
        if(split<0) { branch(vertex,domains[vertex],remaining,alive,domains,paths); return; }
        std::array<std::pair<int,int>,N> order;
        int len=0;
        for(int v=0;v<N;++v) if(remaining&(1u<<v)) order[len++]={domains[v].intersectionSize(misses[v][split]),v};
        std::sort(order.begin(),order.begin()+len);
        for(int j=0;j<len;++j) {
            int v=order[j].second;
            Domain selected=domains[v]&misses[v][split];
            branch(v,selected,remaining,alive,domains,paths);
            domains[v].remove(misses[v][split]);
            if(!domains[v].any()) break;
        }
    }
public:
    void run(int begin,int end,int shard,int shardCount,bool listOnly) {
        makeTables();
        for(int k=begin;k<=end;++k) {
            unsigned inside=(1u<<(k+1))-2, remaining=(1u<<N)-2, outside=remaining&~inside;
            int root=0;
            while(root<Choices && (rows[0][root].p || rows[0][root].q!=inside)) ++root;
            if(root==Choices) throw std::logic_error("missing canonical root");
            chosen[0]=root;
            const Row& row=rows[0][root];
            Domains domains;
            domains.fill(Domain::full());
            for(int i=0;i<N;++i) domains[i].remove(negativeUnary[i]);
            Paths paths;
            paths.negativeSources=inside;
            if(k==1) paths.unaryTargets=1;
            States rootWrong=States::full();
            rootWrong.remove(row.agree);
            paths.witnessCount=2;
            paths.witnesses[0]=rootWrong&half[0];
            paths.witnesses[1]=rootWrong;
            paths.witnesses[1].remove(half[0]);
            for(int i=1;i<N;++i) {
                paths.local[i][0].q=row.neg[i];
                Domain small;
                for(int j=0;j<Choices;++j) if(!rows[i][j].p && count(rows[i][j].q)<k) small.set(j);
                domains[i].remove(small);
                exclude(domains[i],noPos[i][0],row.neg[i]);
                if(inside&(1u<<i)) domains[i].remove(k==1?depends[i][0]:unary[i][0]);
            }
            unsigned ordinal=0,executed=0;
            for(unsigned group:{inside,outside}) if(group) {
                int v=first(group);
                Domains d=domains;
                if(group==outside) for(int i=1;i<=k;++i) d[i].remove(misses[i][1]);
                bool ok=true;
                for(int i=1;i<N;++i) if(!d[i].any()) ok=false;
                if(!ok) continue;
                unsigned rest=group&~(1u<<v), other=remaining&~group;
                Domain mask=d[v]&misses[v][1];
                for(int option:mask) {
                    unsigned q=rows[v][option].q;
                    if(ordered(q,rest)&&ordered(q,other)) {
                        unsigned index=ordinal++;
                        if(listOnly) {
                            std::cout<<"degree "<<k<<" case "<<index<<" v "<<v<<" p "<<rows[v][option].p<<" q "<<q<<'\n';
                            continue;
                        }
                        if(index%unsigned(shardCount)!=unsigned(shard)) continue;
                        ++executed;
                        if(shardCount>1) std::cout<<"starting case "<<index<<" degree "<<k
                            <<", representative "<<v<<", p="<<rows[v][option].p<<", q="<<q<<std::endl;
                        descend(v,option,remaining&~(1u<<v),row.agree,d,paths,{inside,outside},3);
                        if(shardCount>1) std::cout<<"completed case "<<index<<" degree "<<k
                            <<", group representative "<<v<<", p="<<rows[v][option].p<<", q="<<q
                            <<", cumulative nodes "<<nodes<<", tails "<<tails<<std::endl;
                    }
                }
            }
            std::cout<<"order "<<N<<", root degree "<<k<<": "<<nodes<<" internal nodes, "<<tails
                <<" tail tests, "<<std::chrono::duration<double>(Clock::now()-start).count()<<"s, root cases "<<executed<<"/"<<ordinal<<std::endl;
        }
    }
};
template<int N> void replay(int begin,int end,int shard,int shardCount,bool listOnly) {
    auto solver=new Search<N>();
    solver->run(begin,end,shard,shardCount,listOnly);
    delete solver;
}
int main(int argc,char** argv) {
    bool listOnly=argc==5 && std::string(argv[4])=="--list";
    if(argc!=4 && argc!=6 && !listOnly) {
        std::cerr<<"usage: replay N FIRST_DEGREE LAST_DEGREE [--list | SHARD_NUMBER SHARD_COUNT]\n";
        return 2;
    }
    int n=std::stoi(argv[1]),begin=std::stoi(argv[2]),end=std::stoi(argv[3]);
    int shard=argc==6?std::stoi(argv[4]):0, shardCount=argc==6?std::stoi(argv[5]):1;
    if(begin<2||begin>end||end>=n||(n!=8&&n!=9)||shard<0||shard>=shardCount) return 2;
    try {
        if(n==8) replay<8>(begin,end,shard,shardCount,listOnly);
        else replay<9>(begin,end,shard,shardCount,listOnly);
    } catch(const std::exception& err) { std::cerr<<err.what()<<'\n'; return 1; }
}
