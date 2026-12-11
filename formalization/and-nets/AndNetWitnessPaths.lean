import AndNetDescendantCones

/-! Local parity and guaranteed paths at a one-coordinate disagreement. -/

namespace AndNetSubstitution.WitnessPaths

open Relation DescendantCones

variable {ι : Type*} [DecidableEq ι]

abbrev Network (ι : Type*) := (ι → Bool) → ι → Bool

/-- With the state bits removed from edge signs, the weight of an edge is
just whether its destination disagrees with its update. -/
def DisagreementArc (f : Network ι) (x : ι → Bool) (j i : ι) (p : Bool) : Prop :=
  (∃ q, Arc f x j i q) ∧ p = (x i != f x i)

/-- The relabelled walk has the same vertex sequence. Its parity differs only
by the XOR of its endpoints' state bits. In particular a closed walk has
the parity of disagreements among its targets, counted with repetitions. -/
theorem walk_disagreement_parity {f : Network ι} {x : ι → Bool} {a b : ι} {p : Bool}
    (walk : SignedWalk (Arc f x) a b p) :
    SignedWalk (DisagreementArc f x) a b (p ^^ (x a != x b)) := by
  induction walk with
  | nil a => simpa using (SignedWalk.nil (E := DisagreementArc f x) a)
  | @cons a i b p q edge _ ih =>
    have hp : (x a != f x i) = p := edge.2
    have parity : ((x i != f x i) ^^ (q ^^ (x i != x b))) =
        ((p ^^ q) ^^ (x a != x b)) := by
      rw [← hp]
      cases x a <;> cases x i <;> cases x b <;> cases f x i <;> cases q <;> decide
    rw [← parity]
    exact .cons ⟨⟨p, edge⟩, rfl⟩ ih

def AvoidsTarget (f : Network ι) (x : ι → Bool) (w j i : ι) : Prop :=
  i ≠ w ∧ ∃ p, Arc f x j i p

private theorem stable_target_parity {f : Network ι} {x : ι → Bool} {w a b : ι}
    (stable : ∀ i, i ≠ w → f x i = x i)
    (path : ReflTransGen (AvoidsTarget f x w) a b) :
    SignedWalk (Arc f x) a b (x a != x b) := by
  induction path using ReflTransGen.head_induction_on with
  | refl => simpa using (SignedWalk.nil (E := Arc f x) b)
  | @head a i step _ ih =>
    obtain ⟨different, p, edge⟩ := step
    have hp : (x a != f x i) = p := edge.2
    have parity : (p ^^ (x i != x b)) = (x a != x b) := by
      rw [← hp, stable i different]
      cases x a <;> cases x i <;> cases x b <;> decide
    rw [← parity]
    exact .cons edge ih

private theorem append_edge {α : Type*} {E : α → α → Bool → Prop}
    {a b c : α} {p q : Bool} (walk : SignedWalk E a b p) (edge : E b c q) :
    SignedWalk E a c (p ^^ q) := by
  induction walk with
  | nil => simpa using (SignedWalk.cons edge (.nil c))
  | cons first _ ih =>
    rw [Bool.xor_assoc]
    exact .cons first (ih edge)

/-- At a state with exactly one disagreement, no unsigned local path leaving
that coordinate can return to it. This includes a local self-loop. -/
theorem no_return_at_sole_disagreement {f : Network ι} {x : ι → Bool} {w v : ι}
    (hloc : NoLocalNegativeWalk f) (wrong : f x w ≠ x w)
    (stable : ∀ i, i ≠ w → f x i = x i)
    (path : ReflTransGen (AvoidsTarget f x w) w v) :
    ¬ ∃ p, Arc f x v w p := by
  rintro ⟨p, edge⟩
  have hp : (x v != f x w) = p := edge.2
  have parity : ((x w != x v) ^^ p) = true := by
    rw [← hp]
    cases h₁ : x w <;> cases h₂ : x v <;> cases h₃ : f x w <;>
      simp_all
  exact hloc x w (parity ▸ append_edge (stable_target_parity stable path) edge)

/-- Flipping the sole disagreement must activate at least one different
coordinate, provided the update of the flipped coordinate is unchanged. -/
theorem sole_disagreement_has_successor {f : Network ι} {x : ι → Bool} {w : ι}
    (hfixed : ∀ y, f y ≠ y) (wrong : f x w ≠ x w)
    (stable : ∀ i, i ≠ w → f x i = x i)
    (self : f (flip x w) w = f x w) : ∃ v, v ≠ w ∧ ∃ p, Arc f x w v p := by
  classical
  by_contra! h
  apply hfixed (flip x w)
  funext i
  by_cases he : i = w
  · subst i
    rw [self]
    simp only [flip, Function.update_self]
    cases hx : x w <;> cases hf : f x w <;> simp_all
  · have hi := h i he (x w != f x i)
    have same : f (flip x w) i = f x i := by
      by_contra different
      exact hi ⟨fun hrev => different hrev.symm, rfl⟩
    rw [same, stable i he]
    simp [flip, he]

/-- A literal is the only controlling input of its row once all other
literals are known true. The other literals may be known from a partial state. -/
theorem row_at_guaranteed_literal {rows : Rows ι} {x : ι → Bool} {j i : ι} {s : Bool}
    (lit : (j, s) ∈ rows i)
    (rest : ∀ k b, (k, b) ∈ rows i → if k = j then b = s else x k = b) :
    net rows x i = (x j == s) := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    unfold net evalRow at h
    exact List.all_eq_true.mp h (j, s) lit
  · intro h
    unfold net evalRow
    apply List.all_eq_true.mpr
    rintro ⟨k, b⟩ hk
    have hh := rest k b hk
    change (x k == b) = true
    by_cases he : k = j
    · subst k
      have hite : (if j = j then b = s else x j = b) = (b = s) := if_pos rfl
      have eq : b = s := Eq.mp hite hh
      rw [eq]
      exact h
    · simp only [if_neg he] at hh
      simp [hh]

/-- Guaranteed arcs can be taken at the same partial-state completion.
No value for the arc's own source is required. -/
theorem guaranteed_arc {rows : Rows ι} {x : ι → Bool} {j i : ι} {s : Bool}
    (lit : (j, s) ∈ rows i)
    (rest : ∀ k b, (k, b) ∈ rows i → if k = j then b = s else x k = b) :
    Arc (net rows) x j i (!s) := by
  have hbefore := row_at_guaranteed_literal lit (x := x) rest
  have hafter := row_at_guaranteed_literal lit (x := flip x j) (by
    intro k b hk
    by_cases he : k = j
    · simpa [he] using rest k b hk
    · simpa [flip, he] using rest k b hk)
  unfold Arc SignedChange
  rw [hbefore, hafter]
  simp only [flip, Function.update_self]
  cases x j <;> cases s <;> decide

/-- A stable false row with one undecided literal forces that literal false. -/
theorem last_literal_false {rows : Rows ι} {x : ι → Bool} {j i : ι} {s : Bool}
    (falseRow : net rows x i = false) (lit : (j, s) ∈ rows i)
    (rest : ∀ k b, (k, b) ∈ rows i → if k = j then b = s else x k = b) : x j = !s := by
  have h := (row_at_guaranteed_literal lit rest).symm.trans falseRow
  cases hx : x j <;> cases s <;> simp_all

def GuaranteedFrom (rows : Rows ι) (known : ι → Option Bool) (j i : ι) : Prop :=
  ∃ s, (j, s) ∈ rows i ∧
    ∀ k b, (k, b) ∈ rows i → if k = j then b = s else known k = some b

/-- A partial-state path of guaranteed arcs cannot return to the sole
disagreement, regardless of which completion is considered. -/
theorem no_guaranteed_return {rows : Rows ι} {known : ι → Option Bool}
    {x : ι → Bool} {w v : ι}
    (completion : ∀ i b, known i = some b → x i = b)
    (hloc : NoLocalNegativeWalk (net rows)) (wrong : net rows x w ≠ x w)
    (stable : ∀ i, i ≠ w → net rows x i = x i)
    (path : ReflTransGen (fun j i => i ≠ w ∧ GuaranteedFrom rows known j i) w v)
    (back : GuaranteedFrom rows known v w) : False := by
  have active : ∀ j i, GuaranteedFrom rows known j i → ∃ p, Arc (net rows) x j i p := by
    intro j i h
    obtain ⟨s, lit, rest⟩ := h
    refine ⟨!s, guaranteed_arc lit (fun k b hk => ?_)⟩
    have q := rest k b hk
    by_cases he : k = j
    · simpa [he] using q
    · simp only [if_neg he] at q ⊢
      exact completion k b q
  have localPath : ReflTransGen (AvoidsTarget (net rows) x w) w v := by
    clear back
    induction path with
    | refl => exact .refl
    | tail _ step ih => exact ih.tail ⟨step.1, active _ _ step.2⟩
  exact no_return_at_sole_disagreement hloc wrong stable localPath (active v w back)

private theorem true_at_zero_disagreement {rows : Rows ι} {x : ι → Bool} {w : ι}
    (hfixed : ∀ y, net rows y ≠ y) (zero : x w = false)
    (stable : ∀ i, i ≠ w → net rows x i = x i) : net rows x w = true := by
  cases h : net rows x w with
  | true => rfl
  | false =>
    exfalso
    apply hfixed x
    funext i
    by_cases he : i = w
    · subst i
      exact h.trans zero.symm
    · exact stable i he

/-- At a zero-face witness of a negative edge's target, the source needs a
false guard independent of the clamped input. A positive reverse edge is
excluded in the descendant-cone setting. For reciprocal negative edges,
apply this in both orientations to obtain incomparability of the guards. -/
theorem negative_edge_guard {rows : Rows ι} {u v : ι}
    (different : u ≠ v) (uv : Negative rows u v) (noReverse : ¬ Positive rows v u)
    (hfixed : ∀ x, net rows x ≠ x) (face : ZeroFaceFixed rows v) :
    ∃ lit ∈ rows u, lit.1 ≠ v ∧ lit ∉ rows v := by
  classical
  obtain ⟨x, zero, stable⟩ := face
  have hv := true_at_zero_disagreement hfixed zero stable
  change (rows v).all (fun (i, b) => x i == b) = true at hv
  have satisfies := List.all_eq_true.mp hv
  have hu : x u = false := by simpa using satisfies (u, false) uv
  by_contra! h
  have hrow : net rows x u = true := by
    unfold net evalRow
    apply List.all_eq_true.mpr
    rintro ⟨j, b⟩ hj
    by_cases he : j = v
    · subst j
      cases b with
      | false => simp [zero]
      | true => exact (noReverse hj).elim
    · exact satisfies (j, b) (h _ hj he)
  rw [stable u different, hu] at hrow
  contradiction

end AndNetSubstitution.WitnessPaths
