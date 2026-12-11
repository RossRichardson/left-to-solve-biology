import FeliuHelmer

namespace FeliuHelmer.Model

noncomputable section

variable {n : ℕ} (M : Model n)

private theorem sum_affineTerm_le {x : ℝ} (hx : x ∈ M.positiveDomain) :
    (∑ i, affineTerm (M.a i : ℝ) (M.κ i) (M.d i) x) ≤
      ∑ i, if 0 < M.d i then (M.a i : ℝ) else 0 := by
  classical
  apply Finset.sum_le_sum
  intro i _
  have hden : 0 < M.κ i + M.d i * x :=
    (div_pos_iff_of_pos_right (M.c_pos i)).mp (hx.1 i)
  have ha : (0 : ℝ) ≤ M.a i := Nat.cast_nonneg _
  unfold affineTerm
  split_ifs with h
  · apply (div_le_iff₀ hden).mpr
    linarith only [mul_nonneg ha (M.κ_pos i).le,
      show (M.a i : ℝ) * (M.κ i + M.d i * x) =
         (M.a i : ℝ) * M.κ i + (M.a i : ℝ) * x * M.d i by ring]
  · exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ha hx.2.1.le) (le_of_not_gt h)) hden.le

private theorem roots_unique_oriented (hn : 0 < n) (ho : M.ratio 0 < 1)
    (hcount : (∑ i, if 0 < M.d i then (M.a i : ℝ) else 0) ≤ 1)
    {x y : ℝ} (hx : M.scalarRoot x) (hy : M.scalarRoot y) (hxy : x < y) : False := by
  obtain ⟨J, hJ⟩ := M.ratio_jet hn
  have hxS := M.root_mem_positiveDomain ho hx
  have hyS := M.root_mem_positiveDomain ho hy
  have hcont : ContinuousOn M.logLevel M.positiveDomain := by
    intro u hu
    exact (M.logLevel_hasDerivAt hu.1 hu.2.1 hu.2.2 (J.h1 u hu.1)).continuousAt.continuousWithinAt
  have hdom := M.positiveDomain_convex.ordConnected
  have heqx : M.logLevel x = 0 := by
    rw [logLevel, (M.scalarRoot_iff.mp hx).2, div_self hxS.2.1.ne', Real.log_one]
  have heqy : M.logLevel y = 0 := by
    rw [logLevel, (M.scalarRoot_iff.mp hy).2, div_self hyS.2.1.ne', Real.log_one]
  obtain ⟨t, hxt, ht⟩ := exists_deriv_eq_zero hxy (hcont.mono (hdom.out hxS hyS)) (heqx.trans heqy.symm)
  have hS : t ∈ M.positiveDomain := hdom.out hxS hyS ⟨hxt.1.le, hxt.2.le⟩
  have he := M.mul_deriv_logLevel_eq hS.1 hS.2.1 hS.2.2 (J.h1 t hS.1)
  rw [ht, mul_zero] at he
  have hg : 0 < gapRate M.ratio J.f1 t :=
    div_pos (hJ t hS.1) (sub_pos.mpr hS.2.2)
  have hsum := (M.sum_affineTerm_le hS).trans hcount
  unfold scaledLogSlope at he
  linarith [mul_pos hS.2.1 hg]

theorem steady_encard_le_one_of_small_exponents
    (ha : (∑ i, if 0 < M.d i then (M.a i : ℝ) else 0) ≤ 1)
    (hb : (∑ i, if M.d i < 0 then (M.b i : ℝ) else 0) ≤ 1) :
    {x | M.steady x}.encard ≤ 1 := by
  by_cases hn : 0 < n
  · rw [Set.encard_congr (s := {x | M.steady x}) (t := {u | M.scalarRoot u}) M.steadyEquivRoot]
    apply Set.encard_le_one_iff.mpr
    intro x y hx hy
    have aux (N : Model n) (ho : N.ratio 0 < 1)
        (hs : (∑ i, if 0 < N.d i then (N.a i : ℝ) else 0) ≤ 1)
        {u v : ℝ} (hu : N.scalarRoot u) (hv : N.scalarRoot v) : u = v := by
      rcases lt_trichotomy u v with h | h | h
      · exact (N.roots_unique_oriented hn ho hs hu hv h).elim
      · exact h
      · exact (N.roots_unique_oriented hn ho hs hv hu h).elim
    rcases lt_trichotomy (M.ratio 0) 1 with ho | he | ho
    · exact aux M ho ha hx hy
    · exact (M.root_eq_zero_of_ratio_eq_one he hx).trans
        (M.root_eq_zero_of_ratio_eq_one he hy).symm
    · have hs : (∑ i, if 0 < M.swap.d i then (M.swap.a i : ℝ) else 0) ≤ 1 := by
        simpa [swap, d, sub_pos, sub_neg] using hb
      have heq := aux M.swap (M.swap_ratio_zero_lt_one ho) hs
        ((M.swap_scalarRoot x).2 hx) ((M.swap_scalarRoot y).2 hy)
      exact neg_injective heq
  · have heq : n = 0 := Nat.eq_zero_of_not_pos hn
    subst n
    exact Set.encard_le_one_iff.mpr fun _ _ _ _ => Subsingleton.elim _ _

end
end FeliuHelmer.Model
