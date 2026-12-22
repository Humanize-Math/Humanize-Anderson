import PaperAlignment.CommonPhiConePhase

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiConeRatioFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

open Tangent Alarm
open Gauge.Shot (channel channel_norm channel_apply)
namespace PhiPlane
local notation "unitμ" => (volume : Measure UnitTorus)
local notation "mode" => torusOperatorMode 1
variable {κ C r t δ η : ℝ} {U : UnitTorusOperator}


def coneRatio (κ C : ℝ) := 4*(3/κ)*Real.sqrt C/coneFloor κ

theorem ratio_nonneg (hκ : 0 < κ) (C : ℝ) : 0 ≤ coneRatio κ C := by
  unfold coneRatio coneFloor
  positivity

theorem weighted_difference (hκ : 0 < κ) (hr : 0 < r) (hu : r ≤ 1) (k : Grid 4)
    (hc : Mass.SpatialCost (κ/3) C) :
    ‖localWeight κ r (mode k-mode 0)‖ ≤
      coneRatio κ C * (r*Real.sqrt (massiveFrequency 1 k)) * ‖localWeight κ r (mode 0)‖ := by
  let A := 4 * Real.sqrt (massiveFrequency 1 k) * (3/κ*r)
  have he : ‖localWeight κ r (mode k-mode 0)‖ ≤ A*Real.sqrt C*r^2 := by
    have hC := hc.bound
    apply le_of_sq_le_sq _ (by unfold A; positivity)
    rw [← complexL2_integral_norm_sq]
    refine (integral_mono_ae (Lp.memLp _).norm.integrable_sq
      ((Mass.radial_int (κ/3) r).const_mul (A^2)) ?_).trans ?_
    · filter_upwards [weighted_difference_ae hκ hr hu k] with x hx
      refine (pow_le_pow_left₀ (norm_nonneg _) hx 2).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (show Mass.radial (κ/3) r x ^ 2 ≤ Mass.radial (κ/3) r x by
        rw [sq]
        exact mul_le_of_le_one_left (Mass.radial_pos _ _ _).le
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
            (mul_nonneg (by positivity) (div_nonneg dist_nonneg hr.le))))) (sq_nonneg _)
    rw [integral_const_mul]
    conv_rhs => rw [mul_pow,mul_pow,Real.sq_sqrt hC]
    exact (mul_le_mul_of_nonneg_left (hc.integral r hr) (sq_nonneg A)).trans_eq (by ring)
  refine he.trans ?_
  have h₀ : 0 < coneFloor κ := Real.exp_pos _
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (weighted_mode_lower hκ hr hu 0) (mul_nonneg (ratio_nonneg hκ _) (by positivity)))
  unfold A coneRatio
  field_simp
  <;> ring

end PhiPlane
end Critical.Shield.Prescribed
