import PaperAlignment.CommonPhiLowIntegral
import PaperAlignment.CommonPhiLowSecond

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiLowBudgetFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

open Tangent Alarm
open Gauge.Shot (channel channel_norm channel_apply)
namespace PhiPlane
local notation "unitμ" => (volume : Measure UnitTorus)

namespace Micro
variable {U V P : UnitTorusOperator} {A : Hamiltonian}
  {δ c t M : ℝ} {e : UnitTorusL2} {x u v : UnitTorusDomain}


variable {s : ℝ} {a : RealAxis.HeatSymbol}

local notation "f₀" => Mass.unitVector
local notation "c₀" => cutoffGreenSymbol t 1

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
  {R : Z → UnitTorusOperator}

theorem high_price_mean {K D : ℝ} (ht : 0 < t)
    (hR : Integrable R μ) (hr : Integrable (fun z => R z * R z) μ)
    (he : ∀ z, readMode (R z * R z) = ‖R z f₀‖^2)
    (hc : |t*driftRate t (∫ z, R z ∂μ)| ≤ D)
    (hs : Integrable (fun z => smoothed a t (R z)) μ)
    (hu : (∫ z, smoothed a t (R z) ∂μ) ≤ K) :
    Integrable (fun z => highDefect a t (R z)) μ ∧
    readMode (∫ z, R z * R z ∂μ)/t^2 ≤
      1 + 2*D + K + (∫ z, highDefect a t (R z) ∂μ) := by
  have hm := integrable_drift hR t
  have hh : Integrable (fun z => readMode (R z * R z)) μ := readMode.integrable_comp hr
  have hh' : Integrable (fun z => highDefect a t (R z)) μ := by
    refine (((hh.div_const ((c₀)^2)).sub
      ((integrable_const 1).add (hm.const_mul (2*(c₀))))).sub hs).congr (.of_forall fun z => ?_)
    change readMode (R z * R z)/(c₀)^2 - (1+2*(c₀)*driftRate t (R z)) -
      smoothed a t (R z) = _
    rw [fluctuation_price ht (R z) (he z),add_sub_cancel_left]
    rfl
  have hp := integral_mono (hh.div_const (t^2))
    ((((integrable_const 1).add (hm.const_mul (2*(c₀)))).add hs).add hh')
    (fun z => highDefect_price a ht (R z) (he z))
  rw [integral_div,integral_add' (((integrable_const 1).add (hm.const_mul _)).add hs) hh',
    integral_add' ((integrable_const 1).add (hm.const_mul _)) hs,
    integral_add' (integrable_const 1) (hm.const_mul _),integral_const_mul,
    drift_mean hR,integral_const,measureReal_univ_eq_one,one_smul,
    readMode.integral_comp_comm hr] at hp
  refine ⟨hh',hp.trans (add_le_add (add_le_add (add_le_add le_rfl ?_) hu) le_rfl)⟩
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  refine (mul_le_mul_of_nonneg_left (le_abs_self _) (cutoffGreenSymbol_pos ht zero_lt_one).le).trans ?_
  rw [abs_mul,abs_of_pos ht] at hc
  exact (mul_le_mul_of_nonneg_right (cutoffGreenSymbol_le_time zero_lt_one) (abs_nonneg _)).trans hc

end Micro
end PhiPlane
end Critical.Shield.Prescribed
