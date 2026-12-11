import Mathlib.Algebra.Field.Periodic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-! Parameter exchange for the normalized three-variable polynomial ODE.
The linear change of the third variable conjugates the two vector fields. On periodic
solutions its new value is positive whenever the first component is positive. -/

noncomputable section

namespace WilhelmHeinrich

def IsSolution (b c : ℝ) (x y z : ℝ → ℝ) : Prop :=
  ∀ t, HasDerivAt x (x t * (1 - y t)) t ∧
    HasDerivAt y (b * (z t - y t)) t ∧ HasDerivAt z (c * (x t - z t)) t

def exchange (b c : ℝ) (y z : ℝ → ℝ) (t : ℝ) : ℝ :=
  y t + (b / c) * (z t - y t)

/-- The change of variables is inverted by the same formula with exchanged parameters. -/
theorem exchange_inverse {b c : ℝ} (hb : b ≠ 0) (hc : c ≠ 0) (y z : ℝ → ℝ) :
    exchange c b y (exchange b c y z) = z := by
  funext t
  unfold exchange
  field_simp [hb, hc]
  ring

theorem IsSolution.exchange {b c : ℝ} {x y z : ℝ → ℝ}
    (h : IsSolution b c x y z) (hc : c ≠ 0) :
    IsSolution c b x y (WilhelmHeinrich.exchange b c y z) := by
  intro t
  obtain ⟨hx, hy, hz⟩ := h t
  refine ⟨hx, hy.congr_deriv ?_, (hy.add ((hz.sub hy).const_mul (b/c))).congr_deriv ?_⟩
  · unfold WilhelmHeinrich.exchange
    field_simp [hc]
    ring
  · unfold WilhelmHeinrich.exchange
    field_simp [hc]
    ring

theorem solution_exchange_iff {b c : ℝ} {x y z : ℝ → ℝ} (hb : b ≠ 0) (hc : c ≠ 0) :
    IsSolution b c x y z ↔ IsSolution c b x y (exchange b c y z) := by
  refine ⟨fun h => h.exchange hc, fun h => ?_⟩
  simpa only [exchange_inverse hb hc] using h.exchange hb

theorem exchange_periodic {T : ℝ} (b c : ℝ) {y z : ℝ → ℝ}
    (hy : Function.Periodic y T) (hz : Function.Periodic z T) :
    Function.Periodic (exchange b c y z) T := by
  intro t
  simp only [exchange, hy t, hz t]

/-- Every common period, including the least positive one when it exists, is preserved. -/
theorem commonPeriod_exchange_iff {T b c : ℝ} {x y z : ℝ → ℝ} (hb : b ≠ 0) (hc : c ≠ 0) :
    (Function.Periodic x T ∧ Function.Periodic y T ∧ Function.Periodic z T) ↔
    (Function.Periodic x T ∧ Function.Periodic y T ∧ Function.Periodic (exchange b c y z) T) := by
  refine ⟨fun ⟨hx, hy, hz⟩ => ⟨hx, hy, exchange_periodic b c hy hz⟩, ?_⟩
  rintro ⟨hx, hy, hw⟩
  exact ⟨hx, hy, by simpa only [exchange_inverse hb hc] using exchange_periodic c b hy hw⟩

/-- The scalar relation w'=b(x-w) forces the minimum of a periodic w to be positive. -/
theorem positive_of_periodic_relaxation {b T : ℝ} {x w : ℝ → ℝ}
    (hb : b ≠ 0) (hT : 0 < T) (hx : ∀ t, 0 < x t)
    (hp : Function.Periodic w T) (hw : ∀ t, HasDerivAt w (b * (x t - w t)) t) :
    ∀ t, 0 < w t := by
  have hcont : Continuous w := continuous_iff_continuousAt.mpr (fun t => (hw t).continuousAt)
  obtain ⟨m, _, hm⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr hT.le) hcont.continuousOn
  have hglobal (t : ℝ) : w m ≤ w t := by
    obtain ⟨s, hs, heq⟩ := hp.exists_mem_Ico₀ hT t
    rw [heq]
    exact hm ⟨hs.1, hs.2.le⟩
  have hmin : IsLocalMin w m := Filter.Eventually.of_forall hglobal
  have hz := hmin.hasDerivAt_eq_zero (hw m)
  have heq : x m = w m := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hb)
  intro t
  exact (heq ▸ hx m).trans_le (hglobal t)

theorem exchange_positive {b c T : ℝ} {x y z : ℝ → ℝ} (hb : b ≠ 0) (hc : c ≠ 0)
    (hT : 0 < T) (h : IsSolution b c x y z) (hx : ∀ t, 0 < x t)
    (hy : Function.Periodic y T) (hz : Function.Periodic z T) :
    ∀ t, 0 < exchange b c y z t := by
  apply positive_of_periodic_relaxation hb hT hx (exchange_periodic b c hy hz)
  exact fun t => (h.exchange hc t).2.2

end WilhelmHeinrich
