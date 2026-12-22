import Critical.TangentThirdSplit
import Critical.TangentThirdDiagonal


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowDampingFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

/-! External frequencies enter with the polynomial price of the
three-point reading. The internal frequency always carries heat.
Keeping a fixed portion of it avoids imposing a cutoff-independent
bound on the bare high-frequency diagonal of the mean. -/

def damping (s : ℝ) (l : I) := Real.exp (-(s/16) * matrixSymbol 1 l)

theorem damping_pos (s : ℝ) (l : I) : 0 < damping s l := Real.exp_pos _

theorem damping_le {s : ℝ} (hs : 0 ≤ s) (l : I) : damping s l ≤ 1 := by
  rw [damping,Real.exp_le_one_iff,matrixSymbol_one]
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (massiveFrequency_pos zero_lt_one l).le

theorem damping_bound (a : RealAxis.HeatSymbol) (t : ℝ) (k : I) :
    ‖(multiplier a t k:ℂ)‖ * weight (radiusTime t) k ≤ 8*(radiusTime t)^2 *
      Real.exp (-(radiusTime t/4)*matrixSymbol 1 k) * damping (radiusTime t) k :=
  warm_connector a t k

theorem damping_entry (a : RealAxis.HeatSymbol) (t : ℝ) (l : I)
    {C : ℝ} {Y : ℂ} (hc : 0 ≤ C)
    (hy : damping (radiusTime t) l * ‖Y‖ ≤ C * weight (radiusTime t) l) :
    ‖(multiplier a t l:ℂ)*Y‖ ≤
      8*(radiusTime t)^2 * Real.exp (-(radiusTime t/4)*matrixSymbol 1 l) * C := by
  rw [norm_mul]
  apply le_of_mul_le_mul_left _ (damping_pos (radiusTime t) l)
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left hy (norm_nonneg _)).trans ?_
  rw [mul_left_comm, mul_comm C]
  exact (mul_le_mul_of_nonneg_right (damping_bound a t l) hc).trans_eq (by ring)


end Critical.Tangent.Cubic
