import AndNetSubstitution

/-! Changing the state convention at unary AND-network coordinates. -/

namespace AndNetSubstitution
namespace UnaryNormalization

variable {ι : Type*}

def ParentArc (parent : ι → Option (ι × Bool)) (j i : ι) : Prop :=
  ∃ sign, parent i = some (j, sign)

def switchingBit (parent : ι → Option (ι × Bool)) (wellFounded : WellFounded (ParentArc parent)) :
    ι → Bool :=
  wellFounded.fix fun i previous =>
    match h : parent i with
    | none => false
    | some (j, sign) => unaryValue sign (previous j ⟨sign, h⟩)

theorem switchingBit_none (parent : ι → Option (ι × Bool))
    (wf : WellFounded (ParentArc parent)) {i : ι} (h : parent i = none) :
    switchingBit parent wf i = false := by
  unfold switchingBit
  rw [WellFounded.fix_eq]
  split <;> simp_all

theorem switchingBit_some (parent : ι → Option (ι × Bool))
    (wf : WellFounded (ParentArc parent)) {i j : ι} {s : Bool} (h : parent i = some (j, s)) :
    switchingBit parent wf i = unaryValue s (switchingBit parent wf j) := by
  unfold switchingBit
  rw [WellFounded.fix_eq]
  split <;> simp_all
  rcases h with ⟨rfl, _⟩
  rfl

theorem parentArc_wellFounded [Finite ι] (parent : ι → Option (ι × Bool))
    (noCycle : ∀ i, ¬ Relation.TransGen (ParentArc parent) i i) :
    WellFounded (ParentArc parent) := by
  let r := Relation.TransGen (ParentArc parent)
  have : IsTrans ι r := ⟨fun _ _ _ => Relation.TransGen.trans⟩
  have : Std.Irrefl r := ⟨noCycle⟩
  exact Subrelation.wf (fun h => Relation.TransGen.single h)
    (Finite.wellFounded_of_trans_of_irrefl r)

def switchState (b x : ι → Bool) (i : ι) : Bool := x i ^^ b i

@[simp] theorem switchState_twice (b x : ι → Bool) :
    switchState b (switchState b x) = x := by
  funext i
  unfold switchState
  cases b i <;> cases x i <;> rfl

def switchMap (b : ι → Bool) (f : (ι → Bool) → (ι → Bool)) (x : ι → Bool) :
    ι → Bool := switchState b (f (switchState b x))

theorem switch_fixed_iff (b : ι → Bool) (f : (ι → Bool) → (ι → Bool)) :
    (∃ x, switchMap b f x = x) ↔ (∃ x, f x = x) := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨switchState b x, ?_⟩
    have := congrArg (switchState b) hx
    simpa [switchMap] using this
  · rintro ⟨x, hx⟩
    exact ⟨switchState b x, by simp [switchMap, hx]⟩

theorem change_switch :
    ∀ (inFlip outFlip x before after p : Bool),
      SignedChange x (before ^^ outFlip) (after ^^ outFlip) p ↔
        SignedChange (x ^^ inFlip) before after ((p ^^ inFlip) ^^ outFlip) := by
  unfold SignedChange
  decide

section
variable [DecidableEq ι]

theorem switch_flip (b x : ι → Bool) (j : ι) :
    switchState b (flip x j) = flip (switchState b x) j := by
  funext k
  by_cases h : k = j
  · subst k
    simp only [switchState, flip, Function.update_self]
    cases b j <;> cases x j <;> rfl
  · simp [switchState, flip, Function.update_of_ne h]

theorem arc_switch (b : ι → Bool) (f : (ι → Bool) → (ι → Bool))
    (x : ι → Bool) (j i : ι) (p : Bool) :
    Arc (switchMap b f) x j i p ↔
      Arc f (switchState b x) j i ((p ^^ b j) ^^ b i) := by
  unfold Arc switchMap
  rw [switch_flip]
  simpa only [switchState] using
    change_switch (b j) (b i) (x j) (f (switchState b x) i)
      (f (flip (switchState b x) j) i) p

theorem spliceParity : ∀ (p q x y z : Bool),
    (((p ^^ x) ^^ y) ^^ ((q ^^ y) ^^ z)) = (((p ^^ q) ^^ x) ^^ z) := by decide

theorem signedWalk_switch (b : ι → Bool) (f : (ι → Bool) → (ι → Bool))
    (x : ι → Bool) {i j : ι} {p : Bool}
    (w : SignedWalk (Arc (switchMap b f) x) i j p) :
    SignedWalk (Arc f (switchState b x)) i j ((p ^^ b i) ^^ b j) := by
  induction w with
  | nil i =>
    have eq : ((false ^^ b i) ^^ b i) = false := by cases b i <;> rfl
    rw [eq]
    exact .nil i
  | @cons i k j p q e _ ih =>
    rw [← spliceParity p q (b i) (b k) (b j)]
    exact .cons ((arc_switch b f x i k p).mp e) ih

theorem noLocalNegativeWalk_switch (b : ι → Bool) (f : (ι → Bool) → (ι → Bool))
    (h : NoLocalNegativeWalk f) : NoLocalNegativeWalk (switchMap b f) := by
  intro x i w
  have w' := signedWalk_switch b f x w
  have eq : ((true ^^ b i) ^^ b i) = true := by cases b i <;> rfl
  rw [eq] at w'
  exact h _ _ w'

end

theorem switched_literal : ∀ (s a b : Bool), unaryValue s (a ^^ b) = (a == (s ^^ b)) := by
  unfold unaryValue
  decide

theorem evalRow_switch (r : List (ι × Bool)) (b x : ι → Bool) :
    evalRow r (switchState b x) = evalRow (r.map (fun (i, s) => (i, s ^^ b i))) x := by
  induction r with
  | nil => rfl
  | cons j r ih =>
    obtain ⟨i, s⟩ := j
    simp only [evalRow, List.all_cons, List.map_cons] at ih ⊢
    rw [ih]
    simp only [switchState]
    exact congrArg (fun a => a && (r.map (fun (i,s) => (i, s ^^ b i))).all
      (fun (i,s) => x i == s)) (switched_literal s (x i) (b i))

theorem normalized_unary_value : ∀ (s x b : Bool),
    (unaryValue s (x ^^ b) ^^ unaryValue s b) = x := by
  unfold unaryValue
  decide

/-- Complementing only unary coordinates leaves every other conjunction in its
class and turns each unary update into a positive parent literal. -/
theorem normalize_unary [Finite ι] (parent : ι → Option (ι × Bool))
    (noCycle : ∀ i, ¬ Relation.TransGen (ParentArc parent) i i)
    (f : (ι → Bool) → (ι → Bool)) (rows : ι → List (ι × Bool))
    (ordinary : ∀ x i, parent i = none → f x i = evalRow (rows i) x)
    (unary : ∀ x i j s, parent i = some (j, s) → f x i = unaryValue s (x j)) :
    ∃ b : ι → Bool,
      (∀ x i, parent i = none →
        switchMap b f x i = evalRow ((rows i).map (fun (j, s) => (j, s ^^ b j))) x) ∧
      (∀ x i j s, parent i = some (j, s) → switchMap b f x i = x j) := by
  let wf := parentArc_wellFounded parent noCycle
  let b := switchingBit parent wf
  refine ⟨b, ?_, ?_⟩
  · intro x i h
    change (f (switchState b x) i ^^ b i) = _
    rw [ordinary _ i h, show b i = false from switchingBit_none parent wf h]
    simpa using evalRow_switch (rows i) b x
  · intro x i j s h
    change (f (switchState b x) i ^^ b i) = x j
    rw [unary _ i j s h, show b i = unaryValue s (b j) from switchingBit_some parent wf h]
    exact normalized_unary_value s (x j) (b j)

end UnaryNormalization
end AndNetSubstitution
