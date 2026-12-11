import Mathlib

noncomputable section

/-! Signed-flux parametrization of the positive equilibria of the Feliu–Helmer system. -/


namespace FeliuHelmer

structure Model (n : ℕ) where
  a : Fin n → ℕ
  b : Fin n → ℕ
  c : Fin n → ℝ
  κ : Fin n → ℝ
  l₁ : ℝ
  l₂ : ℝ
  different : ∀ i, a i ≠ b i
  c_pos : ∀ i, 0 < c i
  κ_pos : ∀ i, 0 < κ i
  l₁_pos : 0 < l₁
  l₂_pos : 0 < l₂

namespace Model

variable {n : ℕ} (M : Model n)

def d (i : Fin n) : ℝ := (M.b i : ℝ) - M.a i

def monomial (e : Fin n → ℕ) (x : Fin n → ℝ) : ℝ := ∏ i, x i ^ e i

def flux (x : Fin n → ℝ) : ℝ :=
  M.l₁ * monomial M.a x - M.l₂ * monomial M.b x

def steady (x : Fin n → ℝ) : Prop :=
  (∀ i, 0 < x i) ∧ ∀ i,
    M.d i * (M.l₁ * monomial M.a x) - M.d i * (M.l₂ * monomial M.b x)
      - M.c i * x i + M.κ i = 0

def coord (u : ℝ) (i : Fin n) : ℝ := (M.κ i + M.d i * u) / M.c i

def domain : Set ℝ := {u | ∀ i, 0 < M.coord u i}

def forward (u : ℝ) : ℝ := M.l₁ * monomial M.a (M.coord u)

def backward (u : ℝ) : ℝ := M.l₂ * monomial M.b (M.coord u)

def ratio (u : ℝ) : ℝ := M.backward u / M.forward u

def scalarRoot (u : ℝ) : Prop := u ∈ M.domain ∧ M.flux (M.coord u) = u

end Model
end FeliuHelmer

namespace Bio.feliu_helmer_one_reversible_reaction_three_steady_states

/-- For any finite number of variables, network (30) has at most three distinct
positive steady-state concentration vectors. -/
theorem statement (n : ℕ) (M : FeliuHelmer.Model n) :
    {x | M.steady x}.encard ≤ 3 := by
  sorry

end Bio.feliu_helmer_one_reversible_reaction_three_steady_states
