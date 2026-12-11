import FeliuHelmer

open Set

namespace FeliuHelmer

/-- An instance attaining three positive steady states in dimension `n + 1`. -/
noncomputable def dimensionWitness (n : ℕ) : Model (n + 1) where
  a := fun i => if i = 0 then 2 else 0
  b := fun i => (if i = 0 then 2 else 0) + 1
  c := fun _ => 1
  κ := fun _ => 1 / 64
  l₁ := 8
  l₂ := 1
  different := by intro i; omega
  c_pos := by intro i; norm_num
  κ_pos := by intro i; norm_num
  l₁_pos := by norm_num
  l₂_pos := by norm_num

noncomputable def dimensionResidual (n : ℕ) (t : ℝ) : ℝ :=
  8 * t ^ 2 - t ^ (n + 3) + 1 / 64 - t

theorem dimensionWitness_steady_const {n : ℕ} {t : ℝ} (ht : 0 < t)
    (root : dimensionResidual n t = 0) : (dimensionWitness n).steady (fun _ => t) := by
  have ha : Model.monomial (dimensionWitness n).a (fun _ => t) = t ^ 2 := by
    change (∏ i : Fin (n + 1), t ^ (if i = 0 then 2 else 0)) = _
    rw [Finset.prod_eq_single (0 : Fin (n + 1))]
    · simp
    · intro i _ hi
      simp [hi]
    · simp
  have hb : Model.monomial (dimensionWitness n).b (fun _ => t) = t ^ (n + 3) := by
    change (∏ i : Fin (n + 1), t ^ ((if i = 0 then 2 else 0) + 1)) = _
    conv_lhs =>
      simp only [pow_add, pow_one, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
    rw [show (∏ i : Fin (n + 1), t ^ (if i = 0 then 2 else 0)) = t ^ 2 from ha,
      pow_add t n 3]
    ring
  refine ⟨fun _ => ht, fun i => ?_⟩
  rw [ha, hb]
  have hd : (dimensionWitness n).d i = 1 := by simp [Model.d, dimensionWitness]
  rw [hd]
  change 1 * (8 * t ^ 2) - 1 * (1 * t ^ (n + 3)) - 1 * t + 1 / 64 = 0
  linarith [show 8 * t ^ 2 - t ^ (n + 3) + 1 / 64 - t = 0 from root]

theorem three_le_dimensionWitness_steady_encard (n : ℕ) :
    3 ≤ {x | (dimensionWitness n).steady x}.encard := by
  let f := dimensionResidual n
  have hcont : Continuous f := by
    change Continuous (fun t : ℝ => 8 * t ^ 2 - t ^ (n + 3) + 1 / 64 - t)
    fun_prop
  have h₀ : 0 < f 0 := by
    have hpow : (0 : ℝ) ^ (n + 3) = 0 := zero_pow (by omega)
    norm_num [f, dimensionResidual, hpow]
  have h₁ : f (1 / 32) < 0 := by
    have hpow := pow_nonneg (show (0 : ℝ) ≤ 1 / 32 by norm_num) (n + 3)
    dsimp [f, dimensionResidual]
    linarith
  have h₂ : 0 < f (1 / 2) := by
    have hpow : (1 / 2 : ℝ) ^ (n + 3) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    dsimp [f, dimensionResidual]
    linarith
  have h₃ : f 9 < 0 := by
    have hpow : (9 : ℝ) ^ 3 ≤ 9 ^ (n + 3) := pow_le_pow_right₀ (by norm_num) (by omega)
    dsimp [f, dimensionResidual]
    linarith
  obtain ⟨p, hp, hp₀⟩ := intermediate_value_Ioo' (show (0 : ℝ) ≤ 1 / 32 by norm_num)
    hcont.continuousOn ⟨h₁, h₀⟩
  obtain ⟨q, hq, hq₀⟩ := intermediate_value_Ioo (show (1 / 32 : ℝ) ≤ 1 / 2 by norm_num)
    hcont.continuousOn ⟨h₁, h₂⟩
  obtain ⟨r, hr, hr₀⟩ := intermediate_value_Ioo' (show (1 / 2 : ℝ) ≤ 9 by norm_num)
    hcont.continuousOn ⟨h₃, h₂⟩
  have hpq : p < q := hp.2.trans hq.1
  have hqr : q < r := hq.2.trans hr.1
  let point (t : ℝ) : Fin (n + 1) → ℝ := fun _ => t
  have hinj : Function.Injective point := fun _ _ h => congrFun h 0
  have hcard : ({point p, point q, point r} : Set (Fin (n + 1) → ℝ)).encard = 3 :=
    Set.encard_eq_three.mpr ⟨point p, point q, point r, hinj.ne hpq.ne,
      hinj.ne (hpq.trans hqr).ne, hinj.ne hqr.ne, rfl⟩
  rw [← hcard]
  apply Set.encard_le_encard
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl
  · exact dimensionWitness_steady_const hp.1 hp₀
  · exact dimensionWitness_steady_const (hp.1.trans hpq) hq₀
  · exact dimensionWitness_steady_const (hp.1.trans (hpq.trans hqr)) hr₀

end FeliuHelmer

namespace FeliuHelmer

theorem dimensionWitness_steady_encard (n : ℕ) :
    {x | (dimensionWitness n).steady x}.encard = 3 :=
  le_antisymm (dimensionWitness n).steady_encard_le_three
    (three_le_dimensionWitness_steady_encard n)

theorem exists_attaining_model (n : ℕ) (h : 0 < n) :
    ∃ M : Model n, {x | M.steady x}.encard = 3 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  exact ⟨dimensionWitness m, dimensionWitness_steady_encard m⟩

end FeliuHelmer
