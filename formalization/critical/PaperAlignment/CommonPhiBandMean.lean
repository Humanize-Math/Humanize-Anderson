import PaperAlignment.CommonPhiBandWave
import PaperAlignment.CommonPhiLowSecond

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiBandMeanFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {n σ : ℝ}

def bandDefect (a : RealAxis.HeatSymbol) (t σ n : ℝ) (R : UnitTorusOperator) :=
  ‖band a t σ n (fluctuation t R)‖^2

theorem bandDefect_le (a : RealAxis.HeatSymbol) (t σ n : ℝ) (R : UnitTorusOperator) :
    bandDefect a t σ n R ≤ highDefect a t R + smoothed a t R := by
  rw [highDefect,sub_add_cancel]
  apply pow_le_pow_left₀ (norm_nonneg _)
  exact ((band a t σ n).le_of_opNorm_le (band_norm a t σ n) _).trans_eq (one_mul _)

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
  {R : Z → UnitTorusOperator}

theorem band_mean {K D : ℝ} (hR : Integrable R μ)
    (hh : Integrable (fun z => highDefect a t (R z)) μ)
    (hl : Integrable (fun z => smoothed a t (R z)) μ)
    (hu : (∫ z, smoothed a t (R z) ∂μ) ≤ K)
    (he : ∀ z, highDefect a t (R z) ≤
      bandDefect a t σ n (R z) + Real.sqrt n * smoothed a t (R z) + D) :
    Integrable (fun z => bandDefect a t σ n (R z)) μ ∧
    (∫ z, highDefect a t (R z) ∂μ) ≤
      (∫ z, bandDefect a t σ n (R z) ∂μ) + Real.sqrt n*K + D := by
  have hc : Continuous (bandDefect a t σ n) := by
    unfold bandDefect fluctuation
    fun_prop
  have hi : Integrable (fun z => bandDefect a t σ n (R z)) μ := by
    refine (hh.add hl).mono' (hc.comp_aestronglyMeasurable hR.aestronglyMeasurable)
      (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ bandDefect a t σ n (R z) from sq_nonneg _)]
    exact bandDefect_le _ _ _ _ _
  refine ⟨hi,(integral_mono hh ((hi.add (hl.const_mul (Real.sqrt n))).add
    (integrable_const D)) he).trans ?_⟩
  rw [integral_add' (hi.add (hl.const_mul _)) (integrable_const D),
    integral_add' hi (hl.const_mul _),integral_const_mul,
    integral_const,measureReal_univ_eq_one,one_smul]
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hu (Real.sqrt_nonneg _))) le_rfl

end Micro
end PhiPlane
end Critical.Shield.Prescribed
