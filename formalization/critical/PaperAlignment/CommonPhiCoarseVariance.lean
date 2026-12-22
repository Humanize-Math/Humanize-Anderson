import PaperAlignment.CommonPhiCoarseGreen

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiCoarseVarianceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

open Tangent Alarm
open Gauge.Shot (channel channel_norm channel_apply)
namespace PhiPlane
local notation "unitμ" => (volume : Measure UnitTorus)
local notation "mode" => torusOperatorMode 1
variable {κ C r t δ η : ℝ} {U : UnitTorusOperator}



theorem real_centered_square {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    [IsProbabilityMeasure μ] {f g : Z → ℝ} (hf : Integrable f μ)
    (hg : Integrable g μ) (h : ∀ z, f z ^ 2 ≤ g z) :
    Integrable (fun z => (f z - ∫ y, f y ∂μ)^2) μ ∧
    (∫ z, (f z - ∫ y, f y ∂μ)^2 ∂μ) ≤ ∫ z, g z ∂μ := by
  let c := ∫ y, f y ∂μ
  have hh : Integrable (fun y => f y^2) μ := by
    refine hg.mono' ?_ (.of_forall fun z => ?_)
    · exact (show Continuous (fun x : ℝ => x^2) by fun_prop).comp_aestronglyMeasurable
        hf.aestronglyMeasurable
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact h z
  have he (z) : (f z - c)^2 = f z^2 - (2*c)*f z + c^2 := by ring
  change Integrable (fun z => (f z - c)^2) μ ∧ (∫ z, (f z-c)^2 ∂μ) ≤ ∫ z, g z ∂μ
  simp_rw [he]
  have hi := hh.sub' (hf.const_mul (2*c))
  refine ⟨hi.add (integrable_const _),?_⟩
  rw [integral_add hi (integrable_const _),integral_sub hh (hf.const_mul _),
    integral_const_mul,integral_const,measureReal_univ_eq_one,one_smul]
  refine le_trans ?_ (integral_mono hh hg h)
  change _ - (2*c)*c + _ ≤ _
  linarith only [sq_nonneg c]

end PhiPlane
end Critical.Shield.Prescribed
