import AndNetDescendantCones

/-! Expanding an acyclic positive subgraph out of the fixed-point equations
leaves a purely negative network with the same fixed points. -/

namespace AndNetSubstitution.DescendantCones

open Relation

variable {ι : Type*}

/-- The expanded row contains a negative literal for each inhibitor of any
positive ancestor, including inhibitors of the row itself. -/
def ExpandedTrue (rows : Rows ι) (x : ι → Bool) (i : ι) : Prop :=
  ∀ a u, Reaches rows a i → Negative rows u a → x u = false

theorem expanded_true_iff (rows : Rows ι) (x : ι → Bool) (i : ι) :
    ExpandedTrue rows x i ↔
      (∀ u, Negative rows u i → x u = false) ∧
      (∀ j, Positive rows j i → ExpandedTrue rows x j) := by
  constructor
  · intro h
    exact ⟨fun u edge => h i u .refl edge, fun j link a u path edge =>
      h a u (.tail path link) edge⟩
  · rintro ⟨negative, parents⟩ a u path edge
    rcases path.cases_tail with rfl | ⟨j, path, link⟩
    · exact negative u edge
    · exact parents j link a u path edge

theorem row_true_iff (rows : Rows ι) (x : ι → Bool) (i : ι) :
    net rows x i = true ↔
      (∀ u, Negative rows u i → x u = false) ∧
      (∀ j, Positive rows j i → x j = true) := by
  simp only [net, evalRow, List.all_eq_true, beq_iff_eq]
  constructor
  · intro h
    exact ⟨fun j e => h (j, false) e, fun j e => h (j, true) e⟩
  · rintro ⟨negative, positive⟩ ⟨j, b⟩ h
    cases b
    · exact negative j h
    · exact positive j h

/-- Satisfying all expanded all-negative fixed-point equations is equivalent
to being a fixed point of the original AND-net. -/
theorem fixed_iff_negative_closure [Finite ι] (rows : Rows ι)
    (acyclic : ∀ i, ¬ TransGen (Positive rows) i i) (x : ι → Bool) :
    net rows x = x ↔ ∀ i, x i = true ↔ ExpandedTrue rows x i := by
  constructor
  · intro fixed i
    classical
    let order : IsStrictOrder ι (TransGen (Positive rows)) := { irrefl := acyclic }
    have wellFounded : WellFounded (TransGen (Positive rows)) :=
      Set.wellFoundedOn_univ.mp (@Set.Finite.wellFoundedOn _ _ order _ Set.finite_univ)
    refine wellFounded.induction (C := fun i => x i = true ↔ ExpandedTrue rows x i) i ?_
    intro v ih
    rw [← congrFun fixed v, row_true_iff, expanded_true_iff]
    exact and_congr_right fun _ =>
      ⟨fun h j link => (ih j (.single link)).mp (h j link),
       fun h j link => (ih j (.single link)).mpr (h j link)⟩
  · intro expanded
    funext i
    have h : net rows x i = true ↔ x i = true := by
      rw [row_true_iff, expanded i, expanded_true_iff]
      exact and_congr_right fun _ =>
        ⟨fun parents j link => (expanded j).mp (parents j link),
         fun parents j link => (expanded j).mpr (parents j link)⟩
    cases a : net rows x i <;> cases b : x i <;> simp_all

end AndNetSubstitution.DescendantCones
