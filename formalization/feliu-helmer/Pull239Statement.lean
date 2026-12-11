import FeliuHelmer

/-! Compatibility with the finite-set statement proposed in biology PR #239. -/

namespace FeliuHelmer

theorem pull239_statement {n : ℕ} (a b : Fin n → ℕ) (κ c : Fin n → ℝ)
    (hneq : ∀ i, a i ≠ b i) (hκ : ∀ i, 0 < κ i) (hc : ∀ i, 0 < c i)
    (l r : ℝ) (hl : 0 < l) (hr : 0 < r) (T : Finset (Fin n → ℝ))
    (hT : ∀ X ∈ T, (∀ i, 0 < X i) ∧ ∀ i, ((b i : ℝ) - (a i : ℝ)) *
      (l * (∏ j, X j ^ (a j)) - r * (∏ j, X j ^ (b j))) - c i * X i + κ i = 0) :
    T.card ≤ 3 := by
  let model : Model n := ⟨a, b, c, κ, l, r, hneq, hc, hκ, hl, hr⟩
  have subset : (T : Set (Fin n → ℝ)) ⊆ {x | model.steady x} := by
    intro x hx
    have formulas := hT x (Finset.mem_coe.mp hx)
    refine ⟨formulas.1, fun i => ?_⟩
    simpa [model, Model.d, Model.monomial, ← mul_sub] using formulas.2 i
  have card_bound := (Set.encard_le_encard subset).trans model.steady_encard_le_three
  rw [Set.encard_coe_eq_coe_finsetCard] at card_bound
  exact_mod_cast card_bound

end FeliuHelmer

#print axioms FeliuHelmer.pull239_statement
