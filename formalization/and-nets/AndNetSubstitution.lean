import Mathlib

/-! Eliminating one loop-free coordinate from a Boolean network. -/

namespace AndNetSubstitution

section FixedPoints

variable {X B : Type*}

/-- The eliminated coordinate's update depends only on the remaining state. -/
def original (h : X → B) (g : X → B → X) (z : X × B) : X × B :=
  (g z.1 z.2, h z.1)

def reinsert (h : X → B) (x : X) : X × B := (x, h x)

def substituted (h : X → B) (g : X → B → X) (x : X) : X := g x (h x)

def Fixed (f : X → X) := {x : X // f x = x}

/-- Reinsertion and projection are inverse bijections on fixed points. -/
def fixedEquiv (h : X → B) (g : X → B → X) :
    Fixed (substituted h g) ≃ Fixed (original h g) where
  toFun x := ⟨reinsert h x.val, Prod.ext x.property rfl⟩
  invFun z := ⟨z.val.1, by
    have hv : h z.val.1 = z.val.2 := congrArg Prod.snd z.property
    exact (congrArg (g z.val.1) hv).trans (congrArg Prod.fst z.property)⟩
  left_inv _ := rfl
  right_inv z := by
    have hb : h z.val.1 = z.val.2 := congrArg Prod.snd z.property
    exact Subtype.ext (Prod.ext rfl hb)

theorem exists_fixed_iff (h : X → B) (g : X → B → X) :
    (∃ x, substituted h g x = x) ↔ (∃ z, original h g z = z) := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨_, ((fixedEquiv h g) ⟨x, hx⟩).property⟩
  · rintro ⟨z, hz⟩
    exact ⟨_, ((fixedEquiv h g).symm ⟨z, hz⟩).property⟩

end FixedPoints

/-- `negative` is true when the changed output moves opposite to the flipped input. -/
def SignedChange (input before after negative : Bool) : Prop :=
  before ≠ after ∧ (input != before) = negative

/-- A caller may contain the eliminated literal. At the common lift its input is
`neutral`, the value satisfying that literal in every caller that contains it. -/
def gate (uses neutral residual regulator : Bool) : Bool :=
  residual && (!uses || (regulator == neutral))

/-- Exact local Boolean calculation. When a substituted caller changes, the
same sign is carried by either its direct input or a path through the regulator. -/
theorem gate_change_lifts : ∀ (uses neutral src r₀ r₁ h₀ h₁ p : Bool),
    SignedChange src (gate uses neutral r₀ h₀) (gate uses neutral r₁ h₁) p →
    SignedChange src (gate uses neutral r₀ neutral) (gate uses neutral r₁ neutral) p ∨
    ∃ s t : Bool, SignedChange src h₀ h₁ s ∧
      SignedChange neutral (gate uses neutral r₀ neutral) (gate uses neutral r₀ (!neutral)) t ∧
      (s ^^ t) = p := by
  unfold SignedChange gate
  decide

section Rows

variable {ι : Type*}

/-- A literal records the input and its satisfying Boolean value. -/
def evalRow (r : List (ι × Bool)) (x : ι → Bool) : Bool := r.all fun (i,b) => x i == b

/-- A positive occurrence of a conjunction can be replaced by its full literal list. -/
theorem positive_row (uses : Bool) (r h : List (ι × Bool)) (x : ι → Bool) :
    gate uses true (evalRow r x) (evalRow h x) =
      evalRow (r ++ if uses then h else []) x := by
  cases uses <;> simp [gate, evalRow]

/-- A negative occurrence of a unary row is its single complemented literal. -/
theorem negative_unary_row (uses : Bool) (r : List (ι × Bool)) (j : ι) (v : Bool)
    (x : ι → Bool) : gate uses false (evalRow r x) (x j == v) =
      evalRow (r ++ if uses then [(j, !v)] else []) x := by
  cases uses <;> cases v <;> cases hj : x j <;> simp [gate, evalRow, hj]

end Rows

section LocalGraphs

variable {ι : Type*} [DecidableEq ι]

def flip (x : ι → Bool) (j : ι) := Function.update x j (!(x j))

def Arc (f : (ι → Bool) → ι → Bool) (x : ι → Bool) (j i : ι) (p : Bool) : Prop :=
  SignedChange (x j) (f x i) (f (flip x j) i) p

/-- The new coordinate has index `none`. Retained coordinates have indices `some i`. -/
def extend (x : ι → Bool) (b : Bool) : Option ι → Bool
  | none => b
  | some i => x i

def retain (z : Option ι → Bool) (i : ι) := z (some i)

omit [DecidableEq ι] in
@[simp] theorem retain_extend (x : ι → Bool) (b : Bool) : retain (extend x b) = x := rfl

theorem flip_extend_some (x : ι → Bool) (b : Bool) (j : ι) :
    flip (extend x b) (some j) = extend (flip x j) b := by
  funext t
  cases t with
  | none => simp [flip, extend]
  | some i =>
    by_cases e : i = j
    · subst i; simp [flip, extend]
    · simp [flip, extend, Function.update_of_ne, e]

theorem flip_extend_none (x : ι → Bool) (b : Bool) :
    flip (extend x b) none = extend x (!b) := by
  funext t
  cases t <;> simp [flip, extend]

def caller (uses : ι → Bool) (neutral : Bool) (r : (ι → Bool) → ι → Bool)
    (x : ι → Bool) (b : Bool) (i : ι) := gate (uses i) neutral (r x i) b

def fullMap (h : (ι → Bool) → Bool) (uses : ι → Bool) (neutral : Bool)
    (r : (ι → Bool) → ι → Bool) (z : Option ι → Bool) :=
  extend (caller uses neutral r (retain z) (z none)) (h (retain z))

/-- Every reduced local arc lifts at one common original state for the entire
local graph. The local graph makes no independence assumptions on the residual rows. -/
theorem arc_lifts (h : (ι → Bool) → Bool) (uses : ι → Bool) (neutral : Bool)
    (r : (ι → Bool) → ι → Bool) (x : ι → Bool) (j i : ι) (p : Bool)
    (H : Arc (substituted h (caller uses neutral r)) x j i p) :
    let E := Arc (fullMap h uses neutral r) (extend x neutral)
    E (some j) (some i) p ∨
      ∃ s t : Bool, E (some j) none s ∧ E none (some i) t ∧ (s ^^ t) = p := by
  dsimp only
  simp only [Arc, flip_extend_some, flip_extend_none, fullMap, retain_extend, extend, caller]
  exact gate_change_lifts (uses i) neutral (x j) (r x i) (r (flip x j) i) (h x) (h (flip x j)) p H

/-- Walk signs are parity of the number of negative edges. -/
inductive SignedWalk {V : Type*} (E : V → V → Bool → Prop) : V → V → Bool → Prop
  | nil (x : V) : SignedWalk E x x false
  | cons {x y z : V} {p q : Bool} :
    E x y p → SignedWalk E y z q → SignedWalk E x z (p ^^ q)

theorem walk_lifts (h : (ι → Bool) → Bool) (uses : ι → Bool) (neutral : Bool)
    (r : (ι → Bool) → ι → Bool) (x : ι → Bool) {j i : ι} {p : Bool}
    (w : SignedWalk (Arc (substituted h (caller uses neutral r)) x) j i p) :
    SignedWalk (Arc (fullMap h uses neutral r) (extend x neutral)) (some j) (some i) p := by
  induction w with
  | nil j => exact .nil _
  | @cons j k i p q e _ ih =>
    rcases arc_lifts h uses neutral r x j k p e with h₁ | ⟨s,t,h₁,h₂,rfl⟩
    · exact .cons h₁ ih
    · rw [Bool.xor_assoc]
      exact .cons h₁ (.cons h₂ ih)


omit [DecidableEq ι] in
/-- Eliminating the distinguished vertex from the displayed full network
preserves and reflects existence of a fixed point. -/
theorem fullMap_fixed_iff (h : (ι → Bool) → Bool) (uses : ι → Bool) (neutral : Bool)
    (r : (ι → Bool) → ι → Bool) :
    (∃ z, fullMap h uses neutral r z = z) ↔
      ∃ x, substituted h (caller uses neutral r) x = x := by
  constructor
  · rintro ⟨z, hz⟩
    have hv : h (retain z) = z none := congrFun hz none
    refine ⟨retain z, ?_⟩
    funext i
    change caller uses neutral r (retain z) (h (retain z)) i = z (some i)
    rw [hv]
    exact congrFun hz (some i)
  · rintro ⟨x, hx⟩
    refine ⟨extend x (h x), ?_⟩
    funext i
    cases i with
    | none => rfl
    | some i => exact congrFun hx i

/-- This is the parity reachability condition tested by the exhaustive checker. -/
def NoLocalNegativeWalk (f : (ι → Bool) → ι → Bool) : Prop :=
  ∀ x i, ¬ SignedWalk (Arc f x) i i true

theorem noLocalNegativeWalk_substituted
    (h : (ι → Bool) → Bool) (uses : ι → Bool) (neutral : Bool)
    (r : (ι → Bool) → ι → Bool)
    (H : NoLocalNegativeWalk (fullMap h uses neutral r)) :
    NoLocalNegativeWalk (substituted h (caller uses neutral r)) := by
  intro x i w
  exact H (extend x neutral) (some i) (walk_lifts h uses neutral r x w)

/-- An optional literal is trivial when it is absent. -/
def satisfies (requirement : Option Bool) (value : Bool) : Bool :=
  requirement.elim true (fun bit => value == bit)

def unaryValue (sign input : Bool) : Bool := input == sign

def mixedGate (use parent : Option Bool) (residual input regulator : Bool) : Bool :=
  residual && satisfies parent input && satisfies use regulator

/-- An aligned duplicate requests the same parent literal before and after
substitution, which can prevent the direct and indirect edges lifting together. -/
def aligned (use parent : Option Bool) (sign : Bool) : Prop :=
  ∃ bit, use = some bit ∧ parent = some (if bit then sign else !sign)

theorem mixedGate_change_lifts :
    ∀ (use parent : Option Bool) (sign src residual p : Bool),
      ¬ aligned use parent sign →
      SignedChange src
        (mixedGate use parent residual src (unaryValue sign src))
        (mixedGate use parent residual (!src) (unaryValue sign (!src))) p →
      SignedChange src
        (mixedGate use parent residual src (unaryValue sign src))
        (mixedGate use parent residual (!src) (unaryValue sign src)) p ∨
      ∃ s t : Bool, SignedChange src (unaryValue sign src) (unaryValue sign (!src)) s ∧
        SignedChange (unaryValue sign src)
          (mixedGate use parent residual src (unaryValue sign src))
          (mixedGate use parent residual src (!unaryValue sign src)) t ∧
        (s ^^ t) = p := by
  unfold aligned mixedGate satisfies unaryValue SignedChange
  decide

omit [DecidableEq ι] in
theorem mixed_row (use parent : Option Bool) (r : List (ι × Bool)) (x : ι → Bool)
    (j : ι) (s : Bool) :
    mixedGate use parent (evalRow r x) (x j) (unaryValue s (x j)) =
      evalRow (r ++ (parent.map (j, ·)).toList ++
        (use.map (fun bit => (j, if bit then s else !s))).toList) x := by
  cases use <;> cases parent <;> cases s <;> cases hx : x j <;>
    simp [mixedGate, satisfies, evalRow, unaryValue, hx, Bool.and_assoc]

def mixedCaller (use parent : ι → Option Bool) (r : (ι → Bool) → ι → Bool)
    (j : ι) (x : ι → Bool) (b : Bool) (i : ι) :=
  mixedGate (use i) (parent i) (r x i) (x j) b

def mixedFull (use parent : ι → Option Bool) (r : (ι → Bool) → ι → Bool)
    (j : ι) (s : Bool) (z : Option ι → Bool) :=
  extend (mixedCaller use parent r j (retain z) (z none))
    (unaryValue s (retain z j))

theorem mixed_arc_lifts (use parent : ι → Option Bool) (r : (ι → Bool) → ι → Bool)
    (j : ι) (s : Bool) (x : ι → Bool) (k i : ι) (p : Bool)
    (stable : r (flip x j) i = r x i) (noAlign : ¬ aligned (use i) (parent i) s)
    (H : Arc (substituted (fun y => unaryValue s (y j)) (mixedCaller use parent r j))
      x k i p) :
    let E := Arc (mixedFull use parent r j s) (extend x (unaryValue s (x j)))
    E (some k) (some i) p ∨
      ∃ a b : Bool, E (some k) none a ∧ E none (some i) b ∧ (a ^^ b) = p := by
  dsimp only
  by_cases eq : k = j
  · subst k
    have hj : flip x j j = !(x j) := by simp [flip]
    simp only [Arc, substituted, mixedCaller, stable, hj] at H
    simp only [Arc, flip_extend_some, flip_extend_none, mixedFull, retain_extend,
      extend, mixedCaller, stable, hj]
    exact mixedGate_change_lifts (use i) (parent i) s (x j) (r x i) p noAlign H
  · have hj : flip x k j = x j := by simp [flip, Function.update_of_ne (Ne.symm eq)]
    left
    simpa only [Arc, substituted, mixedCaller, flip_extend_some, mixedFull,
      retain_extend, extend, hj] using H

theorem mixed_walk_lifts (use parent : ι → Option Bool) (r : (ι → Bool) → ι → Bool)
    (j : ι) (s : Bool) (x : ι → Bool)
    (stable : ∀ i, r (flip x j) i = r x i)
    (noAlign : ∀ i, ¬ aligned (use i) (parent i) s)
    {k i : ι} {p : Bool}
    (w : SignedWalk (Arc (substituted (fun y => unaryValue s (y j))
      (mixedCaller use parent r j)) x) k i p) :
    SignedWalk (Arc (mixedFull use parent r j s) (extend x (unaryValue s (x j))))
      (some k) (some i) p := by
  induction w with
  | nil k => exact .nil _
  | @cons k d i a b e _ ih =>
    rcases mixed_arc_lifts use parent r j s x k d a (stable d) (noAlign d) e with
      h | ⟨q,t,h₁,h₂,rfl⟩
    · exact .cons h ih
    · rw [Bool.xor_assoc]
      exact .cons h₁ (.cons h₂ ih)

/-- When a unary coordinate has no aligned duplicate, projection preserves
the absence of negative local walks even if the coordinate has both use signs. -/
theorem noLocalNegativeWalk_mixed (use parent : ι → Option Bool)
    (r : (ι → Bool) → ι → Bool) (j : ι) (s : Bool)
    (stable : ∀ x i, r (flip x j) i = r x i)
    (noAlign : ∀ i, ¬ aligned (use i) (parent i) s)
    (H : NoLocalNegativeWalk (mixedFull use parent r j s)) :
    NoLocalNegativeWalk (substituted (fun y => unaryValue s (y j)) (mixedCaller use parent r j)) := by
  intro x i w
  exact H _ _ (mixed_walk_lifts use parent r j s x (stable x) noAlign w)

end LocalGraphs
end AndNetSubstitution
