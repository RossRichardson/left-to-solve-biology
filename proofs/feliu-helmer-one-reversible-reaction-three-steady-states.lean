import Statements.«feliu-helmer-one-reversible-reaction-three-steady-states»

noncomputable section

namespace FeliuHelmer
namespace Model


theorem d_ne_zero {n : ℕ} (M : Model n) (i : Fin n) : M.d i ≠ 0 := by
  intro h
  exact M.different i (by exact_mod_cast (sub_eq_zero.mp h).symm)

theorem zero_mem_domain {n : ℕ} (M : Model n) : 0 ∈ M.domain := by
  intro i
  simpa [coord] using div_pos (M.κ_pos i) (M.c_pos i)

theorem domain_isOpen {n : ℕ} (M : Model n) : IsOpen M.domain := by
  have heq : M.domain = ⋂ i, {u | 0 < M.coord u i} := by
    ext u
    simp [domain]
  rw [heq]
  apply isOpen_iInter_of_finite
  intro i
  apply isOpen_lt continuous_const
  unfold coord
  fun_prop

theorem domain_convex {n : ℕ} (M : Model n) : Convex ℝ M.domain := by
  intro x hx y hy s t hs ht hst i
  have h : 0 < s * M.coord x i + t * M.coord y i := by
    rcases eq_or_lt_of_le ht with he | he
    · have h₁ : s = 1 := by linarith
      simpa [← he, h₁] using hx i
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hs (hx i).le) (mul_pos he (hy i))
  change 0 < M.coord (s * x + t * y) i
  convert h using 1
  simp only [coord]
  field_simp [(M.c_pos i).ne']
  linear_combination (M.κ i) * hst.symm

theorem coord_eq_of_steady {n : ℕ} (M : Model n) {x : Fin n → ℝ} (hx : M.steady x) :
    M.coord (M.flux x) = x := by
  funext i
  apply (div_eq_iff (M.c_pos i).ne').2
  have hi := hx.2 i
  dsimp [flux]
  linarith only [hi, mul_sub (M.d i) (M.l₁ * monomial M.a x) (M.l₂ * monomial M.b x),
    mul_comm (M.c i) (x i)]

theorem scalarRoot_of_steady {n : ℕ} (M : Model n) {x : Fin n → ℝ} (hx : M.steady x) :
    M.scalarRoot (M.flux x) := by
  have h := M.coord_eq_of_steady hx
  exact ⟨by intro i; rw [h]; exact hx.1 i, congrArg M.flux h⟩

theorem steady_of_scalarRoot {n : ℕ} (M : Model n) {u : ℝ} (hu : M.scalarRoot u) : M.steady (M.coord u) := by
  refine ⟨hu.1, fun i => ?_⟩
  have h := hu.2
  change M.l₁ * monomial M.a (M.coord u) - M.l₂ * monomial M.b (M.coord u) = u at h
  rw [← mul_sub, h]
  have hc : M.c i * M.coord u i = M.κ i + M.d i * u := by
    unfold coord
    field_simp [(M.c_pos i).ne']
  rw [hc]
  ring

/-- The scalar variable is the signed flux of the concentration vector. -/
def steadyEquivRoot {n : ℕ} (M : Model n) : {x // M.steady x} ≃ {u // M.scalarRoot u} where
  toFun x := ⟨M.flux x.val, M.scalarRoot_of_steady x.property⟩
  invFun u := ⟨M.coord u.val, M.steady_of_scalarRoot u.property⟩
  left_inv x := Subtype.ext (M.coord_eq_of_steady x.property)
  right_inv u := Subtype.ext u.property.2

theorem forward_pos {n : ℕ} (M : Model n) {u : ℝ} (hu : u ∈ M.domain) : 0 < M.forward u :=
  mul_pos M.l₁_pos (Finset.prod_pos fun i _ => pow_pos (hu i) _)

theorem backward_pos {n : ℕ} (M : Model n) {u : ℝ} (hu : u ∈ M.domain) : 0 < M.backward u :=
  mul_pos M.l₂_pos (Finset.prod_pos fun i _ => pow_pos (hu i) _)

theorem ratio_pos {n : ℕ} (M : Model n) {u : ℝ} (hu : u ∈ M.domain) : 0 < M.ratio u :=
  div_pos (M.backward_pos hu) (M.forward_pos hu)

theorem scalarRoot_iff {n : ℕ} (M : Model n) {u : ℝ} :
    M.scalarRoot u ↔ u ∈ M.domain ∧ M.forward u * (1 - M.ratio u) = u := by
  have h {u : ℝ} (hu : u ∈ M.domain) :
      M.forward u * (1 - M.ratio u) = M.flux (M.coord u) := by
    change M.forward u * (1 - M.backward u / M.forward u) = M.forward u - M.backward u
    field_simp [(M.forward_pos hu).ne']
  exact ⟨fun ⟨hu, hr⟩ => ⟨hu, (h hu).trans hr⟩,
    fun ⟨hu, hr⟩ => ⟨hu, (h hu).symm.trans hr⟩⟩

def swap {n : ℕ} (M : Model n) : Model n where
  a := M.b
  b := M.a
  c := M.c
  κ := M.κ
  l₁ := M.l₂
  l₂ := M.l₁
  different i := (M.different i).symm
  c_pos := M.c_pos
  κ_pos := M.κ_pos
  l₁_pos := M.l₂_pos
  l₂_pos := M.l₁_pos

@[simp] theorem swap_d {n : ℕ} (M : Model n) (i : Fin n) : M.swap.d i = -M.d i := by
  simp [swap, d]

@[simp] theorem swap_coord {n : ℕ} (M : Model n) (u : ℝ) : M.swap.coord (-u) = M.coord u := by
  funext i
  change (M.κ i + M.swap.d i * (-u)) / M.c i = _
  rw [M.swap_d]
  simp [coord]

@[simp] theorem swap_domain {n : ℕ} (M : Model n) (u : ℝ) : -u ∈ M.swap.domain ↔ u ∈ M.domain := by
  simp [domain, swap_coord]

@[simp] theorem swap_forward {n : ℕ} (M : Model n) (u : ℝ) : M.swap.forward (-u) = M.backward u := by
  unfold forward backward
  rw [M.swap_coord]
  rfl

@[simp] theorem swap_backward {n : ℕ} (M : Model n) (u : ℝ) : M.swap.backward (-u) = M.forward u := by
  unfold forward backward
  rw [M.swap_coord]
  rfl

@[simp] theorem swap_ratio {n : ℕ} (M : Model n) (u : ℝ) : M.swap.ratio (-u) = (M.ratio u)⁻¹ := by
  simp [ratio, inv_div]

@[simp] theorem swap_flux {n : ℕ} (M : Model n) (x : Fin n → ℝ) : M.swap.flux x = -M.flux x := by
  simp [flux, swap]

@[simp] theorem swap_scalarRoot {n : ℕ} (M : Model n) (u : ℝ) : M.swap.scalarRoot (-u) ↔ M.scalarRoot u := by
  simp [scalarRoot]

theorem swap_ratio_zero_lt_one {n : ℕ} (M : Model n) (h : 1 < M.ratio 0) : M.swap.ratio 0 < 1 := by
  have h₀ := M.swap_ratio 0
  rw [neg_zero] at h₀
  rw [h₀]
  exact inv_lt_one_of_one_lt₀ h


def scale {n : ℕ} (M : Model n) (i : Fin n) : ℝ := |M.d i| / M.c i

def shift {n : ℕ} (M : Model n) (i : Fin n) : ℝ := M.κ i / |M.d i|

def direction {n : ℕ} (M : Model n) (i : Fin n) : ℝ := if 0 < M.d i then 1 else -1

theorem scale_pos {n : ℕ} (M : Model n) (i : Fin n) : 0 < M.scale i :=
  div_pos (abs_pos.mpr (M.d_ne_zero i)) (M.c_pos i)

theorem shift_pos {n : ℕ} (M : Model n) (i : Fin n) : 0 < M.shift i :=
  div_pos (M.κ_pos i) (abs_pos.mpr (M.d_ne_zero i))

theorem coord_normalized {n : ℕ} (M : Model n) (u : ℝ) (i : Fin n) :
    M.coord u i = M.scale i * (M.shift i + M.direction i * u) := by
  unfold coord scale shift direction
  split_ifs with h
  · rw [abs_of_pos h]
    field_simp [(M.c_pos i).ne', M.d_ne_zero i]
  · rw [abs_of_nonpos (le_of_not_gt h)]
    field_simp [(M.c_pos i).ne', M.d_ne_zero i]
    ring

private theorem pow_cross_le {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    {a b : ℕ} (hab : a ≤ b) : x^b * y^a ≤ y^b * x^a := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hab
  rw [hk, pow_add, pow_add]
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hxy k)
    (mul_nonneg (pow_nonneg hx.le a) (pow_nonneg (hx.le.trans hxy) a))
  linarith only [show x^a * x^k * y^a = x^a * y^a * x^k by ring,
    show y^a * y^k * x^a = x^a * y^a * y^k by ring, h]

theorem ratio_monotone {n : ℕ} (M : Model n) : MonotoneOn M.ratio M.domain := by
  intro x hx y hy hxy
  apply (div_le_div_iff₀ (M.forward_pos hx) (M.forward_pos hy)).2
  have HP : ∀ i, M.coord x i ^ M.b i * M.coord y i ^ M.a i ≤
                  M.coord y i ^ M.b i * M.coord x i ^ M.a i := by
    intro i
    by_cases hab : M.a i ≤ M.b i
    · apply pow_cross_le (hx i) _ hab
      apply (div_le_div_iff_of_pos_right (M.c_pos i)).2
      exact add_le_add_right (mul_le_mul_of_nonneg_left hxy (sub_nonneg.mpr (by exact_mod_cast hab))) _
    · rw [mul_comm (M.coord x i ^ M.b i), mul_comm (M.coord y i ^ M.b i)]
      apply pow_cross_le (hy i) _ (le_of_not_ge hab)
      apply (div_le_div_iff_of_pos_right (M.c_pos i)).2
      exact add_le_add_right (mul_le_mul_of_nonpos_left hxy (sub_nonpos.mpr (by exact_mod_cast (le_of_not_ge hab)))) _
  have H := Finset.prod_le_prod (s := Finset.univ)
    (fun (i : Fin n) _ => mul_nonneg (pow_nonneg (hx i).le (M.b i)) (pow_nonneg (hy i).le (M.a i)))
    (fun i _ => HP i)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib] at H
  have K := mul_le_mul_of_nonneg_left H (mul_nonneg M.l₂_pos.le M.l₁_pos.le)
  unfold backward forward monomial
  convert K using 1 <;> ring

theorem root_eq_zero_of_ratio_eq_one {n : ℕ} (M : Model n) (h₀ : M.ratio 0 = 1) {u : ℝ}
    (hu : M.scalarRoot u) : u = 0 := by
  obtain ⟨hd, heq⟩ := M.scalarRoot_iff.mp hu
  rcases lt_trichotomy u 0 with h | h | h
  · have hR := M.ratio_monotone hd M.zero_mem_domain h.le
    rw [h₀] at hR
    have hp := mul_nonneg (M.forward_pos hd).le (sub_nonneg.mpr hR)
    linarith
  · exact h
  · have hR := M.ratio_monotone M.zero_mem_domain hd h.le
    rw [h₀] at hR
    have hp := mul_nonpos_of_nonneg_of_nonpos (M.forward_pos hd).le (sub_nonpos.mpr hR)
    linarith

theorem root_positive_of_ratio_zero_lt_one {n : ℕ} (M : Model n) (h₀ : M.ratio 0 < 1) {u : ℝ}
    (hu : M.scalarRoot u) : 0 < u ∧ M.ratio u < 1 := by
  obtain ⟨hd, heq⟩ := M.scalarRoot_iff.mp hu
  have h : 0 < u := by
    by_contra! hn
    have hR := (M.ratio_monotone hd M.zero_mem_domain hn).trans_lt h₀
    have hp := mul_pos (M.forward_pos hd) (sub_pos.mpr hR)
    linarith
  refine ⟨h, ?_⟩
  apply sub_pos.mp
  exact pos_of_mul_pos_right (heq.symm ▸ h) (M.forward_pos hd).le


def scaleFactor {n : ℕ} (M : Model n) (i : Fin n) : ℝ :=
  if M.a i < M.b i then M.scale i ^ (M.b i - M.a i)
  else (M.scale i)⁻¹ ^ (M.a i - M.b i)

def ratioScale {n : ℕ} (M : Model n) : ℝ := M.l₂ / M.l₁ * ∏ i, M.scaleFactor i

def ratioFactor {n : ℕ} (M : Model n) (i : Fin n) (u : ℝ) : ℝ :=
  if M.a i < M.b i then (M.shift i + u) ^ (M.b i - M.a i)
  else ((M.shift i - u)⁻¹) ^ (M.a i - M.b i)

theorem ratioScale_pos {n : ℕ} (M : Model n) : 0 < M.ratioScale := by
  apply mul_pos (div_pos M.l₂_pos M.l₁_pos)
  apply Finset.prod_pos
  intro i _
  unfold scaleFactor
  split <;> positivity [M.scale_pos i]

theorem sign_iff {n : ℕ} (M : Model n) (i : Fin n) : 0 < M.d i ↔ M.a i < M.b i := by
  unfold d
  rw [sub_pos]
  exact Nat.cast_lt

theorem coord_of_lt {n : ℕ} (M : Model n) (i : Fin n) (h : M.a i < M.b i) (u : ℝ) :
    M.coord u i = M.scale i * (M.shift i + u) := by
  rw [M.coord_normalized]
  simp [direction, (M.sign_iff i).2 h]

theorem coord_of_not_lt {n : ℕ} (M : Model n) (i : Fin n) (h : ¬ M.a i < M.b i) (u : ℝ) :
    M.coord u i = M.scale i * (M.shift i - u) := by
  rw [M.coord_normalized]
  simp [direction, M.sign_iff, h, sub_eq_add_neg]

theorem ratio_split {n : ℕ} (M : Model n) {u : ℝ} (hu : u ∈ M.domain) :
    M.ratio u = M.ratioScale * ∏ i, M.ratioFactor i u := by
  have hrow (i : Fin n) :
      (M.coord u i ^ M.b i) / (M.coord u i ^ M.a i) =
        M.scaleFactor i * M.ratioFactor i u := by
    have hn := (hu i).ne'
    by_cases h : M.a i < M.b i
    · simp only [scaleFactor, ratioFactor, if_pos h]
      have hpow := pow_add (M.coord u i) (M.b i - M.a i) (M.a i)
      rw [Nat.sub_add_cancel h.le] at hpow
      rw [hpow, mul_div_cancel_right₀ _ (pow_ne_zero _ hn), M.coord_of_lt i h, mul_pow]
    · simp only [scaleFactor, ratioFactor, if_neg h]
      have hpow := pow_add (M.coord u i) (M.a i - M.b i) (M.b i)
      rw [Nat.sub_add_cancel (le_of_not_gt h)] at hpow
      rw [hpow]
      calc
        _ = ((M.coord u i)⁻¹) ^ (M.a i - M.b i) := by
          rw [inv_pow]
          field_simp
        _ = _ := by rw [M.coord_of_not_lt i h, mul_inv, mul_pow]
  unfold ratio ratioScale forward backward monomial
  rw [mul_div_mul_comm, ← Finset.prod_div_distrib]
  simp_rw [hrow]
  rw [Finset.prod_mul_distrib, mul_assoc]


/-- Positive fluxes for which the backward-to-forward ratio is below one. -/
def positiveDomain {n : ℕ} (M : Model n) : Set ℝ := {u | u ∈ M.domain ∧ 0 < u ∧ M.ratio u < 1}

theorem positiveDomain_convex {n : ℕ} (M : Model n) : Convex ℝ M.positiveDomain := by
  apply convex_iff_ordConnected.2
  constructor
  intro x hx y hy z hz
  have hzd := M.domain_convex.ordConnected.out hx.1 hy.1 hz
  exact ⟨hzd, hx.2.1.trans_le hz.1, (M.ratio_monotone hzd hy.1 hz.2).trans_lt hy.2.2⟩

theorem continuous_forward {n : ℕ} (M : Model n) : Continuous M.forward := by
  unfold forward monomial coord
  fun_prop

theorem continuous_backward {n : ℕ} (M : Model n) : Continuous M.backward := by
  unfold backward monomial coord
  fun_prop

theorem continuousOn_ratio {n : ℕ} (M : Model n) : ContinuousOn M.ratio M.domain :=
  M.continuous_backward.continuousOn.div M.continuous_forward.continuousOn
    (fun _ hu => (M.forward_pos hu).ne')

theorem positiveDomain_isOpen {n : ℕ} (M : Model n) : IsOpen M.positiveDomain := by
  have hi := M.continuousOn_ratio.isOpen_inter_preimage M.domain_isOpen (isOpen_Iio (a := (1 : ℝ)))
  have heq : M.positiveDomain = (M.domain ∩ M.ratio ⁻¹' Set.Iio 1) ∩ Set.Ioi 0 := by
    ext u
    change (_ ∧ _ ∧ _) ↔ (_ ∧ _) ∧ _
    tauto
  rw [heq]
  exact hi.inter isOpen_Ioi

theorem root_mem_positiveDomain {n : ℕ} (M : Model n) (h : M.ratio 0 < 1) {u : ℝ} (hu : M.scalarRoot u) :
    u ∈ M.positiveDomain :=
  ⟨hu.1, M.root_positive_of_ratio_zero_lt_one h hu⟩


/-- Orientation reversal identifies the scalar root sets by reflection. -/
def swapRootEquiv {n : ℕ} (M : Model n) : {u // M.scalarRoot u} ≃ {u // M.swap.scalarRoot u} where
  toFun u := ⟨-u.val, (M.swap_scalarRoot _).2 u.property⟩
  invFun u := ⟨-u.val, (M.swap_scalarRoot _).1 (by simpa using u.property)⟩
  left_inv u := Subtype.ext (neg_neg _)
  right_inv u := Subtype.ext (neg_neg _)

/-- It suffices to count the strict, positive-flux orientation. -/
theorem steady_encard_le_three_of_normalized {n : ℕ} (M : Model n)
    (h : ∀ N : Model n, N.ratio 0 < 1 → {u | N.scalarRoot u}.encard ≤ 3) :
    {x | M.steady x}.encard ≤ 3 := by
  rw [Set.encard_congr (s := {x | M.steady x}) (t := {u | M.scalarRoot u}) M.steadyEquivRoot]
  rcases lt_trichotomy (M.ratio 0) 1 with h₀ | h₀ | h₀
  · exact h M h₀
  · have hs : {u | M.scalarRoot u} ⊆ ({0} : Set ℝ) := by
      intro x hx
      exact M.root_eq_zero_of_ratio_eq_one h₀ hx
    calc {u | M.scalarRoot u}.encard ≤ ({0} : Set ℝ).encard := Set.encard_le_encard hs
         _ ≤ 3 := by norm_num
  · rw [Set.encard_congr (s := {u | M.scalarRoot u}) (t := {u | M.swap.scalarRoot u}) M.swapRootEquiv]
    exact h M.swap (M.swap_ratio_zero_lt_one h₀)

/-- The dimension-zero convention contributes at most its unique empty state. -/
theorem zero_dimensional_bound (N : Model 0) : {x | N.steady x}.encard ≤ 3 := by
  have hs : {x | N.steady x} ⊆ ({fun _ => 0} : Set (Fin 0 → ℝ)) := by
    intro x _
    exact Subsingleton.elim _ _
  calc {x | N.steady x}.encard ≤ ({fun _ => 0} : Set (Fin 0 → ℝ)).encard := Set.encard_le_encard hs
       _ ≤ 3 := by norm_num

end Model
end FeliuHelmer

namespace FeliuHelmer


structure PosJet3On (s : Set ℝ) (f : ℝ → ℝ) where
  f1 : ℝ → ℝ
  f2 : ℝ → ℝ
  f3 : ℝ → ℝ
  h1 : ∀ x ∈ s, HasDerivAt f (f1 x) x
  h2 : ∀ x ∈ s, HasDerivAt f1 (f2 x) x
  h3 : ∀ x ∈ s, HasDerivAt f2 (f3 x) x
  f_pos : ∀ x ∈ s, 0 < f x
  f1_nonneg : ∀ x ∈ s, 0 ≤ f1 x
  f2_nonneg : ∀ x ∈ s, 0 ≤ f2 x
  f3_nonneg : ∀ x ∈ s, 0 ≤ f3 x

namespace PosJet3On


def const (s : Set ℝ) (c : ℝ) (hc : 0 < c) : PosJet3On s (fun _ => c) where
  f1 := fun _ => 0
  f2 := fun _ => 0
  f3 := fun _ => 0
  h1 := fun x _ => hasDerivAt_const x c
  h2 := fun x _ => hasDerivAt_const x 0
  h3 := fun x _ => hasDerivAt_const x 0
  f_pos := fun _ _ => hc
  f1_nonneg := fun _ _ => le_rfl
  f2_nonneg := fun _ _ => le_rfl
  f3_nonneg := fun _ _ => le_rfl

def mul {s : Set ℝ} {f g : ℝ → ℝ} (F : PosJet3On s f) (G : PosJet3On s g) :
    PosJet3On s (fun x => f x * g x) where
  f1 := fun x => F.f1 x * g x + f x * G.f1 x
  f2 := fun x => F.f2 x * g x + 2 * F.f1 x * G.f1 x + f x * G.f2 x
  f3 := fun x => F.f3 x * g x + 3 * F.f2 x * G.f1 x +
    3 * F.f1 x * G.f2 x + f x * G.f3 x
  h1 := fun x hx => (F.h1 x hx).mul (G.h1 x hx)
  h2 := by
    intro x hx
    convert ((F.h2 x hx).mul (G.h1 x hx)).add ((F.h1 x hx).mul (G.h2 x hx)) using 1 <;> first | rfl | ring
  h3 := by
    intro x hx
    convert (((F.h3 x hx).mul (G.h1 x hx)).add
      (((F.h2 x hx).const_mul 2).mul (G.h2 x hx))).add
      ((F.h1 x hx).mul (G.h3 x hx)) using 1 <;> first | rfl | ring
  f_pos := fun x hx => mul_pos (F.f_pos x hx) (G.f_pos x hx)
  f1_nonneg := by
    intro x hx
    exact add_nonneg (mul_nonneg (F.f1_nonneg x hx) (G.f_pos x hx).le)
      (mul_nonneg (F.f_pos x hx).le (G.f1_nonneg x hx))
  f2_nonneg := by
    intro x hx
    have := F.f2_nonneg x hx
    have := G.f2_nonneg x hx
    have := F.f1_nonneg x hx
    have := G.f1_nonneg x hx
    have := F.f_pos x hx
    have := G.f_pos x hx
    positivity
  f3_nonneg := by
    intro x hx
    have := F.f3_nonneg x hx
    have := G.f3_nonneg x hx
    have := F.f2_nonneg x hx
    have := G.f2_nonneg x hx
    have := F.f1_nonneg x hx
    have := G.f1_nonneg x hx
    have := F.f_pos x hx
    have := G.f_pos x hx
    positivity

theorem mul_f1_pos_left {s : Set ℝ} {f g : ℝ → ℝ} (F : PosJet3On s f) (G : PosJet3On s g) {x : ℝ} (hx : x ∈ s)
    (h : 0 < F.f1 x) : 0 < (F.mul G).f1 x := by
  exact add_pos_of_pos_of_nonneg (mul_pos h (G.f_pos x hx))
    (mul_nonneg (F.f_pos x hx).le (G.f1_nonneg x hx))

theorem mul_f1_pos_right {s : Set ℝ} {f g : ℝ → ℝ} (F : PosJet3On s f) (G : PosJet3On s g) {x : ℝ} (hx : x ∈ s)
    (h : 0 < G.f1 x) : 0 < (F.mul G).f1 x := by
  exact add_pos_of_nonneg_of_pos (mul_nonneg (F.f1_nonneg x hx) (G.f_pos x hx).le)
    (mul_pos (F.f_pos x hx) h)

def affine (s : Set ℝ) (k : ℝ) (hk : ∀ x ∈ s, 0 < k + x) :
    PosJet3On s (fun x => k + x) where
  f1 := fun _ => 1
  f2 := fun _ => 0
  f3 := fun _ => 0
  h1 := by
    intro x hx
    convert (hasDerivAt_const x k).add (hasDerivAt_id' (x := x)) using 1 <;> first | rfl | simp
  h2 := fun x _ => hasDerivAt_const x 1
  h3 := fun x _ => hasDerivAt_const x 0
  f_pos := hk
  f1_nonneg := fun _ _ => zero_le_one
  f2_nonneg := fun _ _ => le_rfl
  f3_nonneg := fun _ _ => le_rfl

private theorem hasDerivAt_inv_sub (k x : ℝ) (h : 0 < k - x) :
    HasDerivAt (fun y => (k - y)⁻¹) (((k - x)⁻¹)^2) x := by
  have D : HasDerivAt (fun y => k - y) (-1 : ℝ) x := by
    convert (hasDerivAt_const x k).sub (hasDerivAt_id' (x := x)) using 1 <;> first | rfl | simp
  convert D.inv (ne_of_gt h) using 1 <;> first | rfl | simp [div_eq_mul_inv, inv_pow]

def invSub (s : Set ℝ) (k : ℝ) (hk : ∀ x ∈ s, 0 < k - x) :
    PosJet3On s (fun x => (k - x)⁻¹) where
  f1 := fun x => ((k - x)⁻¹)^2
  f2 := fun x => 2 * ((k - x)⁻¹)^3
  f3 := fun x => 6 * ((k - x)⁻¹)^4
  h1 := fun x hx => hasDerivAt_inv_sub k x (hk x hx)
  h2 := by
    intro x hx
    convert (hasDerivAt_inv_sub k x (hk x hx)).pow 2 using 1 <;> first | rfl | ring
  h3 := by
    intro x hx
    convert ((hasDerivAt_inv_sub k x (hk x hx)).pow 3).const_mul 2 using 1 <;> first | rfl | ring
  f_pos := fun x hx => inv_pos.mpr (hk x hx)
  f1_nonneg := by
    intro x hx
    positivity
  f2_nonneg := by
    intro x hx
    have := hk x hx
    positivity
  f3_nonneg := by
    intro x hx
    positivity

noncomputable def pow {s : Set ℝ} {f : ℝ → ℝ} (F : PosJet3On s f) :
    (n : ℕ) → PosJet3On s (fun x => f x ^ n)
  | 0 => by simpa using const s 1 zero_lt_one
  | n+1 => by simpa [pow_succ] using (F.pow n).mul F

theorem affine_f1_pos (s : Set ℝ) (k : ℝ) (hk : ∀ x ∈ s, 0 < k + x)
    (x : ℝ) : 0 < (affine s k hk).f1 x := zero_lt_one

theorem invSub_f1_pos (s : Set ℝ) (k : ℝ) (hk : ∀ x ∈ s, 0 < k - x)
    (x : ℝ) (hx : x ∈ s) : 0 < (invSub s k hk).f1 x := by
  change 0 < ((k - x)⁻¹)^2
  have := hk x hx
  positivity

theorem exists_pow_pos {s : Set ℝ} {f : ℝ → ℝ} (F : PosJet3On s f) (hF : ∀ x ∈ s, 0 < F.f1 x)
    (n : ℕ) :
    ∃ J : PosJet3On s (fun x => f x ^ (n+1)), ∀ x ∈ s, 0 < J.f1 x := by
  have Fp := F.pow n
  have H : ∃ J : PosJet3On s (fun x => f x ^ n * f x), ∀ x ∈ s, 0 < J.f1 x :=
    ⟨Fp.mul F, fun x hx => mul_f1_pos_right Fp F hx (hF x hx)⟩
  rw [show (fun x => f x ^ (n+1)) = (fun x => f x ^ n * f x) by funext x; rw [pow_succ]]
  exact H

theorem exists_prod_pos {s : Set ℝ} {ι : Type*} (h : ι → ℝ → ℝ) (A : Finset ι)
    (Js : ∀ i ∈ A, ∃ J : PosJet3On s (h i), ∀ x ∈ s, 0 < J.f1 x)
    (hne : A.Nonempty) :
    ∃ J : PosJet3On s (fun x => ∏ i ∈ A, h i x), ∀ x ∈ s, 0 < J.f1 x := by
  classical
  revert hne Js
  induction A using Finset.induction_on with
  | empty =>
    simp
  | @insert a A ha ih =>
    intro Js _
    obtain ⟨F, hF⟩ := Js a (Finset.mem_insert_self a A)
    by_cases hA : A.Nonempty
    · obtain ⟨G, hG⟩ := ih (fun i hi => Js i (Finset.mem_insert_of_mem hi)) hA
      have H : ∃ J : PosJet3On s (fun x => h a x * ∏ i ∈ A, h i x),
          ∀ x ∈ s, 0 < J.f1 x :=
        ⟨F.mul G, fun x hx => mul_f1_pos_left F G hx (hF x hx)⟩
      rw [show (fun x => ∏ i ∈ insert a A, h i x) =
        (fun x => h a x * ∏ i ∈ A, h i x) by funext x; rw [Finset.prod_insert ha]]
      exact H
    · have he : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
      subst A
      rw [show (fun x => ∏ i ∈ insert a (∅ : Finset ι), h i x) = h a by funext x; simp]
      exact ⟨F, hF⟩

def congr {s : Set ℝ} {f g : ℝ → ℝ} (F : PosJet3On s f) (hs : IsOpen s) (h : Set.EqOn f g s) :
    PosJet3On s g where
  f1 := F.f1
  f2 := F.f2
  f3 := F.f3
  h1 := by
    intro x hx
    apply (F.h1 x hx).congr_of_eventuallyEq
    filter_upwards [hs.mem_nhds hx] with y hy
    exact (h hy).symm
  h2 := F.h2
  h3 := F.h3
  f_pos := fun x hx => h hx ▸ F.f_pos x hx
  f1_nonneg := F.f1_nonneg
  f2_nonneg := F.f2_nonneg
  f3_nonneg := F.f3_nonneg

end PosJet3On


end FeliuHelmer

namespace FeliuHelmer.Model


theorem factor_jet {n : ℕ} (M : Model n) (i : Fin n) :
    ∃ J : PosJet3On M.domain (M.ratioFactor i), ∀ x ∈ M.domain, 0 < J.f1 x := by
  by_cases h : M.a i < M.b i
  · have hk (x) (hx : x ∈ M.domain) : 0 < M.shift i + x := by
      have hp := hx i
      rw [M.coord_of_lt i h x] at hp
      exact pos_of_mul_pos_right hp (M.scale_pos i).le
    let F := PosJet3On.affine M.domain (M.shift i) hk
    have hF (x) (_ : x ∈ M.domain) : 0 < F.f1 x := PosJet3On.affine_f1_pos _ _ _ _
    have hn : M.b i - M.a i - 1 + 1 = M.b i - M.a i := by omega
    have H := F.exists_pow_pos hF (M.b i - M.a i - 1)
    rw [hn] at H
    rw [show M.ratioFactor i = (fun x => (M.shift i + x) ^ (M.b i - M.a i)) by
      funext x; simp [ratioFactor, h]]
    exact H
  · have h' : M.b i < M.a i := lt_of_le_of_ne (Nat.le_of_not_gt h) (M.different i).symm
    have hk (x) (hx : x ∈ M.domain) : 0 < M.shift i - x := by
      have hp := hx i
      rw [M.coord_of_not_lt i h x] at hp
      exact pos_of_mul_pos_right hp (M.scale_pos i).le
    let F := PosJet3On.invSub M.domain (M.shift i) hk
    have hF (x) (hx : x ∈ M.domain) : 0 < F.f1 x := PosJet3On.invSub_f1_pos _ _ _ _ hx
    have hn : M.a i - M.b i - 1 + 1 = M.a i - M.b i := by omega
    have H := F.exists_pow_pos hF (M.a i - M.b i - 1)
    rw [hn] at H
    rw [show M.ratioFactor i = (fun x => ((M.shift i - x)⁻¹) ^ (M.a i - M.b i)) by
      funext x; simp [ratioFactor, h]]
    exact H

theorem ratio_jet {n : ℕ} (M : Model n) (hn : 0 < n) :
    ∃ J : PosJet3On M.domain M.ratio, ∀ x ∈ M.domain, 0 < J.f1 x := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨G, hG⟩ := PosJet3On.exists_prod_pos M.ratioFactor Finset.univ
    (fun i _ => M.factor_jet i) hne
  let F := PosJet3On.const M.domain M.ratioScale M.ratioScale_pos
  have hEq : Set.EqOn (fun x => M.ratioScale * ∏ i, M.ratioFactor i x) M.ratio M.domain :=
    fun _ hx => (M.ratio_split hx).symm
  exact ⟨(F.mul G).congr M.domain_isOpen hEq,
    fun x hx => F.mul_f1_pos_right G hx (hG x hx)⟩

end FeliuHelmer.Model

open Filter
open scoped Topology BigOperators


namespace FeliuHelmer

/-- The contribution of the logarithmic derivative of the gap to one. -/
def gapRate (R R₁ : ℝ → ℝ) (x : ℝ) : ℝ := R₁ x / (1 - R x)

def gapSlope (R R₁ R₂ : ℝ → ℝ) (x : ℝ) : ℝ :=
  R₂ x / (1 - R x) + (R₁ x)^2 / (1 - R x)^2

def gapCurvature (R R₁ R₂ R₃ : ℝ → ℝ) (x : ℝ) : ℝ :=
  R₃ x / (1 - R x) + 3 * R₁ x * R₂ x / (1 - R x)^2 +
    2 * (R₁ x)^3 / (1 - R x)^3

theorem gapRate_hasDerivAt {R R₁ R₂ : ℝ → ℝ} {x : ℝ}
    (hR : HasDerivAt R (R₁ x) x) (h₁ : HasDerivAt R₁ (R₂ x) x)
    (hr : R x < 1) : HasDerivAt (gapRate R R₁) (gapSlope R R₁ R₂ x) x := by
  have hd := (hasDerivAt_const x (1:ℝ)).sub hR
  have hn : 1 - R x ≠ 0 := ne_of_gt (sub_pos.mpr hr)
  apply (h₁.div hd hn).congr_deriv
  simp [gapSlope, Pi.sub_apply]
  field_simp [hn]

theorem gapSlope_hasDerivAt {R R₁ R₂ R₃ : ℝ → ℝ} {x : ℝ}
    (hR : HasDerivAt R (R₁ x) x) (h₁ : HasDerivAt R₁ (R₂ x) x)
    (h₂ : HasDerivAt R₂ (R₃ x) x) (hr : R x < 1) :
    HasDerivAt (gapSlope R R₁ R₂) (gapCurvature R R₁ R₂ R₃ x) x := by
  have hd := (hasDerivAt_const x (1:ℝ)).sub hR
  have hn : 1 - R x ≠ 0 := ne_of_gt (sub_pos.mpr hr)
  have hd₂ := hd.pow 2
  apply ((h₂.div hd hn).add ((h₁.pow 2).div hd₂ (pow_ne_zero 2 hn))).congr_deriv
  simp [gapCurvature, Pi.sub_apply]
  field_simp [hn]
  ring

theorem gapSlope_pos {R R₁ R₂ : ℝ → ℝ} {x : ℝ} (hr : R x < 1)
    (hp : 0 < R₁ x) (hq : 0 ≤ R₂ x) : 0 < gapSlope R R₁ R₂ x := by
  unfold gapSlope
  have := sub_pos.mpr hr
  positivity

theorem gapCurvature_pos {R R₁ R₂ R₃ : ℝ → ℝ} {x : ℝ} (hr : R x < 1)
    (hp : 0 < R₁ x) (hq : 0 ≤ R₂ x) (hs : 0 ≤ R₃ x) :
    0 < gapCurvature R R₁ R₂ R₃ x := by
  unfold gapCurvature
  have := sub_pos.mpr hr
  positivity

def affineTerm (a c s x : ℝ) : ℝ := a*x*s/(c+s*x)
def affineSlope (a c s x : ℝ) : ℝ := a*s*c/(c+s*x)^2
def affineCurvature (a c s x : ℝ) : ℝ := -2*a*s^2*c/(c+s*x)^3

theorem affineTerm_hasDerivAt (a c s x : ℝ) (h : 0 < c+s*x) :
    HasDerivAt (affineTerm a c s) (affineSlope a c s x) x := by
  have hd := (hasDerivAt_const x c).add ((hasDerivAt_id x).const_mul s)
  have hn := ((hasDerivAt_id x).const_mul a).mul_const s
  apply (hn.div hd (ne_of_gt h)).congr_deriv
  simp [affineSlope]
  ring

theorem affineSlope_hasDerivAt (a c s x : ℝ) (h : 0 < c+s*x) :
    HasDerivAt (affineSlope a c s) (affineCurvature a c s x) x := by
  have hd := ((hasDerivAt_const x c).add ((hasDerivAt_id x).const_mul s)).pow 2
  apply ((hasDerivAt_const x (a*s*c)).div hd (pow_ne_zero 2 (ne_of_gt h))).congr_deriv
  simp [affineCurvature]
  field_simp [ne_of_gt h]


def scaledLogSlope {ι : Type*} (I : Finset ι) (a c s : ι → ℝ) (R R₁ : ℝ → ℝ) (x : ℝ) : ℝ :=
  (∑ i ∈ I, affineTerm (a i) (c i) (s i) x) - x * gapRate R R₁ x - 1

def scaledLogSlopeD {ι : Type*} (I : Finset ι) (a c s : ι → ℝ) (R R₁ R₂ : ℝ → ℝ) (x : ℝ) : ℝ :=
  (∑ i ∈ I, affineSlope (a i) (c i) (s i) x) - (gapRate R R₁ x + x * gapSlope R R₁ R₂ x)

def scaledLogSlopeDD {ι : Type*} (I : Finset ι) (a c s : ι → ℝ) (R R₁ R₂ R₃ : ℝ → ℝ) (x : ℝ) : ℝ :=
  (∑ i ∈ I, affineCurvature (a i) (c i) (s i) x) -
    (2 * gapSlope R R₁ R₂ x + x * gapCurvature R R₁ R₂ R₃ x)

theorem scaledLogSlope_hasDerivAt {ι : Type*} {I : Finset ι} {a c s : ι → ℝ} {R R₁ R₂ : ℝ → ℝ} {x : ℝ}
    (hd : ∀ i ∈ I, 0 < c i + s i * x) (hr : R x < 1)
    (hR : HasDerivAt R (R₁ x) x) (h₁ : HasDerivAt R₁ (R₂ x) x) :
    HasDerivAt (scaledLogSlope I a c s R R₁) (scaledLogSlopeD I a c s R R₁ R₂ x) x := by
  have hs := HasDerivAt.fun_sum (fun i hi => affineTerm_hasDerivAt (a i) (c i) (s i) x (hd i hi))
  have ht := (hasDerivAt_id x).mul (gapRate_hasDerivAt hR h₁ hr)
  apply ((hs.sub ht).sub_const 1).congr_deriv
  simp [scaledLogSlopeD]

theorem scaledLogSlopeD_hasDerivAt {ι : Type*} {I : Finset ι} {a c s : ι → ℝ} {R R₁ R₂ R₃ : ℝ → ℝ} {x : ℝ}
    (hd : ∀ i ∈ I, 0 < c i + s i * x) (hr : R x < 1)
    (hR : HasDerivAt R (R₁ x) x) (h₁ : HasDerivAt R₁ (R₂ x) x) (h₂ : HasDerivAt R₂ (R₃ x) x) :
    HasDerivAt (scaledLogSlopeD I a c s R R₁ R₂) (scaledLogSlopeDD I a c s R R₁ R₂ R₃ x) x := by
  have hs := HasDerivAt.fun_sum (fun i hi => affineSlope_hasDerivAt (a i) (c i) (s i) x (hd i hi))
  have ht := (hasDerivAt_id x).mul (gapSlope_hasDerivAt hR h₁ h₂ hr)
  apply (hs.sub ((gapRate_hasDerivAt hR h₁ hr).add ht)).congr_deriv
  simp [scaledLogSlopeDD]
  ring

theorem scaledLogSlopeDD_neg {ι : Type*} {I : Finset ι} {a c s : ι → ℝ} {R R₁ R₂ R₃ : ℝ → ℝ} {x : ℝ}
    (ha : ∀ i ∈ I, 0 ≤ a i) (hc : ∀ i ∈ I, 0 ≤ c i) (hd : ∀ i ∈ I, 0 < c i + s i * x)
    (hx : 0 < x) (hr : R x < 1) (hp : 0 < R₁ x) (hq : 0 ≤ R₂ x) (ht : 0 ≤ R₃ x) :
    scaledLogSlopeDD I a c s R R₁ R₂ R₃ x < 0 := by
  have hsum : (∑ i ∈ I, affineCurvature (a i) (c i) (s i) x) ≤ 0 := by
    apply Finset.sum_nonpos
    intro i hi
    have ha' := ha i hi
    have hc' := hc i hi
    have hd' := hd i hi
    unfold affineCurvature
    apply div_nonpos_of_nonpos_of_nonneg _ (pow_nonneg hd'.le _)
    rw [show -2 * a i * s i ^ 2 * c i = -(2 * a i * s i ^ 2 * c i) by ring]
    exact neg_nonpos.mpr (by positivity)
  have hs := gapSlope_pos hr hp hq
  have ht' := gapCurvature_pos hr hp hq ht
  unfold scaledLogSlopeDD
  linarith [mul_pos hx ht']

/-- On an open convex domain the scaled logarithmic derivative is strictly concave. -/
theorem strictConcaveOn_scaledLogSlope {ι : Type*} {I : Finset ι} {a c s : ι → ℝ}
    {R R₁ R₂ R₃ : ℝ → ℝ} {S : Set ℝ} (hopen : IsOpen S) (hconv : Convex ℝ S)
    (ha : ∀ i ∈ I, 0 ≤ a i) (hc : ∀ i ∈ I, 0 ≤ c i)
    (hd : ∀ x ∈ S, ∀ i ∈ I, 0 < c i + s i * x)
    (hx : ∀ x ∈ S, 0 < x) (hr : ∀ x ∈ S, R x < 1)
    (hp : ∀ x ∈ S, 0 < R₁ x) (hq : ∀ x ∈ S, 0 ≤ R₂ x) (ht : ∀ x ∈ S, 0 ≤ R₃ x)
    (hR : ∀ x ∈ S, HasDerivAt R (R₁ x) x)
    (h₁ : ∀ x ∈ S, HasDerivAt R₁ (R₂ x) x)
    (h₂ : ∀ x ∈ S, HasDerivAt R₂ (R₃ x) x) :
    StrictConcaveOn ℝ S (scaledLogSlope I a c s R R₁) := by
  have hf (x) (h : x ∈ S) := scaledLogSlope_hasDerivAt (a := a) (hd x h) (hr x h) (hR x h) (h₁ x h)
  apply strictConcaveOn_of_deriv2_neg' hconv (fun x h => (hf x h).continuousAt.continuousWithinAt)
  intro x h
  have he : deriv (scaledLogSlope I a c s R R₁) =ᶠ[𝓝 x] scaledLogSlopeD I a c s R R₁ R₂ :=
    (hopen.eventually_mem h).mono (fun y hy => (hf y hy).deriv)
  change deriv (deriv (scaledLogSlope I a c s R R₁)) x < 0
  rw [he.deriv_eq, (scaledLogSlopeD_hasDerivAt (a := a) (hd x h) (hr x h) (hR x h) (h₁ x h) (h₂ x h)).deriv]
  exact scaledLogSlopeDD_neg ha hc (hd x h) (hx x h) (hr x h) (hp x h) (hq x h) (ht x h)

end FeliuHelmer

open scoped BigOperators

namespace FeliuHelmer
namespace Model

private theorem coordPower_hasDerivAt {n : ℕ} (M : Model n) (i : Fin n) (u : ℝ) (hu : u ∈ M.domain) :
    HasDerivAt (fun y => (M.coord y i) ^ M.a i)
      ((M.coord u i) ^ M.a i * ((M.a i : ℝ) * M.d i / (M.κ i + M.d i * u))) u := by
  have hd : HasDerivAt (fun y => M.coord y i) (M.d i / M.c i) u := by
    apply (((hasDerivAt_const u (M.κ i)).add ((hasDerivAt_id u).const_mul (M.d i))).div_const (M.c i)).congr_deriv
    simp
  have hc := (M.c_pos i).ne'
  have hx : M.κ i + M.d i * u ≠ 0 := by
    have h := hu i
    change 0 < (M.κ i + M.d i * u) / M.c i at h
    exact ((div_pos_iff_of_pos_right (M.c_pos i)).mp h).ne'
  apply (hd.fun_pow (M.a i)).congr_deriv
  cases h : M.a i with
  | zero => simp
  | succ e =>
    simp [pow_succ, coord, Nat.cast_succ]
    field_simp [hc, hx]

/-- Derivative of the forward monomial at every point of the physical domain. -/
theorem forward_hasDerivAt_logSlope {n : ℕ} (M : Model n) {u : ℝ} (hu : u ∈ M.domain) :
    HasDerivAt M.forward (M.forward u * ∑ i, (M.a i : ℝ) * M.d i / (M.κ i + M.d i * u)) u := by
  have haux (I : Finset (Fin n)) :
      HasDerivAt (fun y => ∏ i ∈ I, (M.coord y i) ^ M.a i)
        ((∏ i ∈ I, (M.coord u i) ^ M.a i) * ∑ i ∈ I, (M.a i : ℝ) * M.d i / (M.κ i + M.d i * u)) u := by
    induction I using Finset.induction_on with
    | empty => simpa using hasDerivAt_const u (1 : ℝ)
    | @insert i I hi ih =>
      simp only [Finset.prod_insert hi, Finset.sum_insert hi]
      apply ((M.coordPower_hasDerivAt i u hu).fun_mul ih).congr_deriv
      ring
  apply ((haux Finset.univ).const_mul M.l₁).congr_deriv
  simp [forward, monomial, mul_assoc]

def logLevel {n : ℕ} (M : Model n) (u : ℝ) : ℝ := Real.log (M.forward u * (1 - M.ratio u) / u)

/-- The numerator of the derivative of the logarithmic level function is the
strictly concave function of the curvature calculation. -/
theorem logLevel_hasDerivAt {n : ℕ} (M : Model n) {u : ℝ} {R₁ : ℝ → ℝ} (hu : u ∈ M.domain)
    (hx : 0 < u) (hr : M.ratio u < 1) (hd : HasDerivAt M.ratio (R₁ u) u) :
    HasDerivAt M.logLevel
      (scaledLogSlope Finset.univ (fun i => (M.a i : ℝ)) M.κ M.d M.ratio R₁ u / u) u := by
  have hf := M.forward_hasDerivAt_logSlope hu
  have hgap := (hasDerivAt_const u (1:ℝ)).sub hd
  have hquot := (hf.mul hgap).div (hasDerivAt_id u) hx.ne'
  have hp := M.forward_pos hu
  have hden : 0 < M.forward u * (1 - M.ratio u) / u := div_pos (mul_pos hp (sub_pos.mpr hr)) hx
  apply (hquot.log hden.ne').congr_deriv
  have he : (∑ i, affineTerm (M.a i : ℝ) (M.κ i) (M.d i) u) =
      u * ∑ i, (M.a i : ℝ) * M.d i / (M.κ i + M.d i*u) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold affineTerm
    ring
  simp [scaledLogSlope, gapRate, he]
  field_simp [hx.ne', hp.ne', (sub_pos.mpr hr).ne']
  ring

theorem mul_deriv_logLevel_eq {n : ℕ} (M : Model n) {u : ℝ} {R₁ : ℝ → ℝ} (hu : u ∈ M.domain)
    (hx : 0 < u) (hr : M.ratio u < 1) (hd : HasDerivAt M.ratio (R₁ u) u) :
    u * deriv M.logLevel u = scaledLogSlope Finset.univ (fun i => (M.a i : ℝ)) M.κ M.d M.ratio R₁ u := by
  rw [(M.logLevel_hasDerivAt hu hx hr hd).deriv]
  field_simp [hx.ne']

end Model
end FeliuHelmer

open Set

namespace RolleBound

/-- If `u * f'` is strictly concave on an interval, no four increasing points of
the interval can have the same `f` value. The multiplier is arbitrary because we
only use that zeros of `f'` are zeros of `u * f'`. -/
theorem no_four_equal_of_strictConcaveOn
    {s : Set ℝ} {f u : ℝ → ℝ} (hf : ContinuousOn f s)
    (hconcave : StrictConcaveOn ℝ s (fun x => u x * deriv f x))
    {a b c d : ℝ} (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hd : d ∈ s)
    (hab : a < b) (hbc : b < c) (hcd : c < d)
    (fab : f a = f b) (fbc : f b = f c) (fcd : f c = f d) : False := by
  have interval := hconcave.1.ordConnected
  obtain ⟨p, hp, hp₀⟩ := exists_deriv_eq_zero hab (hf.mono (interval.out ha hb)) fab
  obtain ⟨q, hq, hq₀⟩ := exists_deriv_eq_zero hbc (hf.mono (interval.out hb hc)) fbc
  obtain ⟨r, hr, hr₀⟩ := exists_deriv_eq_zero hcd (hf.mono (interval.out hc hd)) fcd
  have hps : p ∈ s := interval.out ha hb ⟨hp.1.le, hp.2.le⟩
  have hrs : r ∈ s := interval.out hc hd ⟨hr.1.le, hr.2.le⟩
  have hslopes := hconcave.slope_anti_adjacent hps hrs (hp.2.trans hq.1) (hq.2.trans hr.1)
  simp [hp₀, hq₀, hr₀] at hslopes

/-- A strictly negative second derivative on the interior suffices for the
same root bound. The interval can have open or closed ends. -/
theorem no_four_equal_of_deriv2_neg
    {s : Set ℝ} {f u : ℝ → ℝ} (hs : Convex ℝ s) (hf : ContinuousOn f s)
    (hh : ContinuousOn (fun x => u x * deriv f x) s)
    (hh'' : ∀ x ∈ interior s, deriv (deriv (fun t => u t * deriv f t)) x < 0)
    {a b c d : ℝ} (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hd : d ∈ s)
    (hab : a < b) (hbc : b < c) (hcd : c < d)
    (fab : f a = f b) (fbc : f b = f c) (fcd : f c = f d) : False := by
  have hconcave := strictConcaveOn_of_deriv2_neg hs hh (by simpa using hh'')
  exact no_four_equal_of_strictConcaveOn hf hconcave ha hb hc hd hab hbc hcd fab fbc fcd

/-- A subset of a linear order with no strictly increasing four-term sequence
has at most three elements, including when finiteness was not given. -/
theorem encard_le_three_of_no_four_increasing {α : Type*} [LinearOrder α] {s : Set α}
    (h : ∀ {a b c d : α}, a ∈ s → b ∈ s → c ∈ s → d ∈ s →
      a < b → b < c → c < d → False) : s.encard ≤ 3 := by
  by_contra hn
  have h4 : 4 ≤ s.encard := (ENat.natCast_add_one_le_iff (m := 3)).2 (lt_of_not_ge hn)
  obtain ⟨t, hts, ht⟩ := exists_subset_encard_eq h4
  have hfin : t.Finite := finite_of_encard_eq_coe (k := 4) ht
  have hcard : hfin.toFinset.card = 4 := by
    exact_mod_cast hfin.encard_eq_coe_toFinset_card.symm.trans ht
  let e := hfin.toFinset.orderEmbOfFin hcard
  have he (i : Fin 4) : e i ∈ s := hts (hfin.mem_toFinset.mp (Finset.orderEmbOfFin_mem _ _ i))
  exact h (he 0) (he 1) (he 2) (he 3) (e.strictMono (by decide : (0 : Fin 4) < 1))
    (e.strictMono (by decide : (1 : Fin 4) < 2)) (e.strictMono (by decide : (2 : Fin 4) < 3))

/-- An equivalence carries the bound to a second set without any order on it. -/
theorem encard_le_three_of_equiv_of_no_four_increasing
    {α β : Type*} [LinearOrder α] {s : Set α} {t : Set β} (e : t ≃ s)
    (h : ∀ {a b c d : α}, a ∈ s → b ∈ s → c ∈ s → d ∈ s →
      a < b → b < c → c < d → False) : t.encard ≤ 3 := by
  rw [Set.encard_congr e]
  exact encard_le_three_of_no_four_increasing h

end RolleBound

namespace FeliuHelmer.Model


private theorem affine_pos {n : ℕ} (M : Model n) {x : ℝ} (hx : x ∈ M.domain) (i : Fin n) :
    0 < M.κ i + M.d i * x := by
  have h : 0 < (M.κ i + M.d i * x) / M.c i := hx i
  exact (div_pos_iff_of_pos_right (M.c_pos i)).mp h

private theorem logLevel_zero {n : ℕ} (M : Model n) {x : ℝ} (hx : M.scalarRoot x) (hp : 0 < x) :
    M.logLevel x = 0 := by
  rw [logLevel, (M.scalarRoot_iff.mp hx).2, div_self hp.ne', Real.log_one]

private theorem no_four_oriented {n : ℕ} (M : Model n) (hn : 0 < n) (ho : M.ratio 0 < 1)
    {a b c d : ℝ} (ha : M.scalarRoot a) (hb : M.scalarRoot b)
    (hc : M.scalarRoot c) (hd : M.scalarRoot d)
    (hab : a < b) (hbc : b < c) (hcd : c < d) : False := by
  obtain ⟨J, hJ⟩ := M.ratio_jet hn
  have hcont : ContinuousOn M.logLevel M.positiveDomain := by
    intro x hx
    exact (M.logLevel_hasDerivAt hx.1 hx.2.1 hx.2.2 (J.h1 x hx.1)).continuousAt.continuousWithinAt
  have hsc : StrictConcaveOn ℝ M.positiveDomain
      (scaledLogSlope Finset.univ (fun i => (M.a i : ℝ)) M.κ M.d M.ratio J.f1) :=
    strictConcaveOn_scaledLogSlope M.positiveDomain_isOpen M.positiveDomain_convex
      (fun i _ => Nat.cast_nonneg (M.a i)) (fun i _ => (M.κ_pos i).le)
      (fun _ hx i _ => M.affine_pos hx.1 i) (fun _ hx => hx.2.1) (fun _ hx => hx.2.2)
      (fun x hx => hJ x hx.1) (fun x hx => J.f2_nonneg x hx.1)
      (fun x hx => J.f3_nonneg x hx.1) (fun x hx => J.h1 x hx.1)
      (fun x hx => J.h2 x hx.1) (fun x hx => J.h3 x hx.1)
  have hs : StrictConcaveOn ℝ M.positiveDomain (fun x => x * deriv M.logLevel x) :=
    hsc.congr fun x hx => (M.mul_deriv_logLevel_eq hx.1 hx.2.1 hx.2.2 (J.h1 x hx.1)).symm
  have has := M.root_mem_positiveDomain ho ha
  have hbs := M.root_mem_positiveDomain ho hb
  have hcs := M.root_mem_positiveDomain ho hc
  have hds := M.root_mem_positiveDomain ho hd
  exact RolleBound.no_four_equal_of_strictConcaveOn hcont hs has hbs hcs hds hab hbc hcd
    ((M.logLevel_zero ha has.2.1).trans (M.logLevel_zero hb hbs.2.1).symm)
    ((M.logLevel_zero hb hbs.2.1).trans (M.logLevel_zero hc hcs.2.1).symm)
    ((M.logLevel_zero hc hcs.2.1).trans (M.logLevel_zero hd hds.2.1).symm)

/-- Feliu–Helmer Conjecture 4.1, upper bound, in every finite dimension. -/
theorem steady_encard_le_three {n : ℕ} (M : Model n) : {x | M.steady x}.encard ≤ 3 := by
  by_cases hn : 0 < n
  · apply M.steady_encard_le_three_of_normalized
    intro N ho
    apply RolleBound.encard_le_three_of_no_four_increasing
    exact fun ha hb hc hd hab hbc hcd => N.no_four_oriented hn ho ha hb hc hd hab hbc hcd
  · have hn' : n = 0 := Nat.eq_zero_of_not_pos hn
    subst n
    exact M.zero_dimensional_bound

end FeliuHelmer.Model

namespace FeliuHelmer

/-- A one-variable model attaining three positive steady states. -/
noncomputable def witness : Model 1 where
  a := fun _ => 2
  b := fun _ => 3
  c := fun _ => 11
  κ := fun _ => 6
  l₁ := 6
  l₂ := 1
  different := by intro i; decide
  c_pos := by intro i; norm_num
  κ_pos := by intro i; norm_num
  l₁_pos := by norm_num
  l₂_pos := by norm_num

theorem witness_steady_const_iff (x : ℝ) :
    witness.steady (fun _ => x) ↔ 0 < x ∧ (x - 1) * (x - 2) * (x - 3) = 0 := by
  unfold Model.steady Model.d Model.monomial
  norm_num [witness, Fin.prod_univ_one]
  have hpoly : 6 * x ^ 2 - x ^ 3 - 11 * x + 6 = -((x - 1) * (x - 2) * (x - 3)) := by
    ring
  simp [hpoly]

theorem three_le_witness_steady_encard : 3 ≤ {x | witness.steady x}.encard := by
  let point (r : ℝ) : Fin 1 → ℝ := fun _ => r
  have hinj : Function.Injective point := fun _ _ h => congrFun h 0
  have hcard : ({point 1, point 2, point 3} : Set (Fin 1 → ℝ)).encard = 3 := by
    apply Set.encard_eq_three.mpr
    exact ⟨point 1, point 2, point 3, hinj.ne (by norm_num), hinj.ne (by norm_num),
      hinj.ne (by norm_num), rfl⟩
  rw [← hcard]
  apply Set.encard_le_encard
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl <;> apply (witness_steady_const_iff _).2 <;> norm_num

end FeliuHelmer

namespace FeliuHelmer

theorem witness_steady_encard : {x | witness.steady x}.encard = 3 :=
  le_antisymm witness.steady_encard_le_three three_le_witness_steady_encard

end FeliuHelmer


namespace Bio.feliu_helmer_one_reversible_reaction_three_steady_states

theorem proof : type_of% @statement := by
  intro n M
  exact M.steady_encard_le_three

end Bio.feliu_helmer_one_reversible_reaction_three_steady_states
