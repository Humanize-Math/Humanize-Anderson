import PaperAlignment.CommonPhiLowArc

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiLowIntegralFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
  {R S : Z → UnitTorusOperator}

theorem integrable_drift (hR : Integrable R μ) (t : ℝ) :
    Integrable (fun z => driftRate t (R z)) μ :=
  ((readMode.integrable_comp hR).sub (integrable_const _)).div_const _

theorem drift_mean (hR : Integrable R μ) (t : ℝ) :
    (∫ z, driftRate t (R z) ∂μ) = driftRate t (∫ z, R z ∂μ) := by
  have hr : Integrable (fun z => readMode (R z)) μ := readMode.integrable_comp hR
  unfold driftRate
  rw [integral_div,integral_sub hr (integrable_const _),
    integral_const,measureReal_univ_eq_one,one_smul,readMode.integral_comp_comm hR]

theorem low_mean {g K : ℝ} (hR : Integrable R μ) (hS : Integrable S μ) (ht : (1+g)*s=t)
    (hg : 0 < g) (hd : 0 < δ)
    (h : ∀ z, smoothed a t (R z) ≤ (2/δ+2/g)*(t*(driftRate t (R z) - driftRate s (S z))))
    (hr : |t*driftRate t (∫ z, R z ∂μ)| ≤ K) (hs : |s*driftRate s (∫ z, S z ∂μ)| ≤ K) :
    Integrable (fun z => smoothed a t (R z)) μ ∧
    (∫ z, smoothed a t (R z) ∂μ) ≤ (2/δ+2/g)*((2+g)*K) := by
  have hu := (((integrable_drift hR t).sub (integrable_drift hS s)).const_mul t).const_mul
    (2/δ+2/g)
  have hc : Continuous (smoothed a t) := by
    unfold smoothed fluctuation
    fun_prop
  have hi : Integrable (fun z => smoothed a t (R z)) μ := by
    refine hu.mono' (hc.comp_aestronglyMeasurable hR.aestronglyMeasurable) (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ smoothed a t (R z) from sq_nonneg _)]
    exact h z
  refine ⟨hi,(integral_mono hi hu h).trans ?_⟩
  rw [integral_const_mul,integral_const_mul,integral_sub' (integrable_drift hR t)
    (integrable_drift hS s),drift_mean hR,drift_mean hS]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hz := mul_le_mul_of_nonneg_left (abs_le.mp hs).1 (show 0 ≤ 1+g by positivity)
  rw [←mul_assoc (1+g) s,ht] at hz
  linarith only [hz,(abs_le.mp hr).2]

end Micro
end PhiPlane
end Critical.Shield.Prescribed
