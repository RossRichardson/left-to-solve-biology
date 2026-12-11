# Order-eight LRAT certificate

This replay regenerates one canonical SAT instance at a time and checks a CaDiCaL LRAT proof with `cake_lpr`. The 125 cases exhaust every normalized order-eight minimum counterexample. The earlier independent enumeration handles orders below eight. Ruet's explicit twelve-vertex example supplies the upper bound. [Unary normalization and independent native replay](../andnet-native/README.md) · [Ruet, Theorem A](https://arxiv.org/abs/1512.01573)

| Minimum degree of a true row at zero | Refuted cases |
| ---: | ---: |
| 2 | 36 |
| 3 | 35 |
| 4 | 27 |
| 5 | 18 |
| 6 | 9 |
| 7 | 0 |

## Coverage

Unary normalization makes all unary rows positive. A row true at zero therefore has at least two negative literals. Choose such a row of minimum degree $k$, relabel it as row zero, and label its inputs from 1 through $k$. At the state where only coordinate zero is set, some other row must be true. If one is in the root's negative input group, select a representative there. Otherwise select one from the complement and require every row in the first group to be false at that state.

The second row can have coordinate zero as a positive input and must have only negative inputs elsewhere. The case where it belongs to the root's negative input group and uses coordinate zero positively would already have a negative local two-cycle at zero. This removes that case. The two groups can each be sorted by the second row's negative inputs. Inside the resulting subgroups, relabel the remaining vertices in a topological order of their induced positive arcs. These simultaneous choices give the case units in `sat_root_cases.py`. For degree seven the second row would have to lie in the input group and use at least seven negative inputs. It has at most six available, so there is no such case.

For each instance the clauses encode the literal choices, evaluation at every Boolean state, and lack of a fixed point. A transitive order allows every positive global edge and rules out a positive global cycle. The state-local preorder and parity colours are equivalent to the absence of negative cycles at that state. Additional necessary conditions use minimality under face restriction and under unary substitution. [Base encoding and substitution arguments](README.md)

In particular, the restriction to any proper coordinate face inherits the absence of negative local cycles, so a minimum counterexample must have a fixed point of the restricted map in every such face. The certified formula adds those witnesses for faces fixing one or two coordinates. [Lean lemmas for face restriction and its fixed-point witness](../AndNetFaceWitness.lean)

The certified formula also requires every all-negative row at vertex $v$ to have at least one negative parent outside $v$'s positive reach. To see this, fix $v=1$ and take a fixed point of the restricted map. Then $v$'s update must be zero, so some negative parent is one. Choose the earliest such parent $w$ in a topological ordering of positive edges. If there is a positive path from $v$ to $w$, each row along the path is true at the face fixed point. Turn the other active negative parents of $v$ to zero. They are later than $w$, so none is a positive input to the path, and lowering them can only satisfy more negative inputs. Every path edge remains active and the negative edge from $w$ into $v$ becomes active. The resulting negative local cycle proves the required escape exists.

## Reproduction

The Python code uses the standard library to regenerate DIMACS. In the external replay below, CaDiCaL emits binary LRAT and `cake_lpr` independently accepts each proof. The checker selection follows the problem's verification note. The ordinary desk Docker runner only mounts `run.py` and does not provide these executables. [Problem verification note](https://github.com/lefttosolve-bio/left-to-solve-biology/blob/main/problems/and-net-no-local-negative-cycle-no-fixed-point-min-dimension.json) · [Ordinary runner](https://github.com/lefttosolve-bio/left-to-solve-biology/blob/main/tools/biology_run.sh)

```sh
python3 replay_lrat.py 8 --cadical /path/to/cadical --cake-lpr /path/to/cake_lpr --save-proofs proofs
python3 replay_lrat.py 8 --cake-lpr /path/to/cake_lpr --read-proofs proofs
```

Generation used CaDiCaL 2.1.2 bundled with Lean 4.33.1. The verifier used the released ARMv8 assembly of `cake_lpr` at commit `033aad53d1733bd4b8ca41cf6f1b5fb5d84f8de2`. All proofs passed. The two generation batches spent 126.63 seconds generating proofs and 44.74 seconds checking the uncompressed proofs on the development Mac, excluding compression and DIMACS output. A single sequential replay from the saved archive verified all 125 cases in 67.72 seconds including formula generation and decompression. [Pinned cake_lpr source](https://github.com/tanyongkiam/cake_lpr/tree/033aad53d1733bd4b8ca41cf6f1b5fb5d84f8de2)

The 125 binary traces total 699,517,546 bytes. Gzip reduces them to 334,801,175 bytes. Each proof is regenerated from its exact DIMACS input, and the input and refutation hashes are recorded in [certificate-sha256.tsv](certificate-sha256.tsv).
