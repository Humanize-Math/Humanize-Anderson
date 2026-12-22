import PaperAlignment.CommonPhiMicroForm

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiMicroIntegralFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

open Tangent Alarm
open Gauge.Shot (channel channel_norm channel_apply)
namespace PhiPlane
local notation "unitμ" => (volume : Measure UnitTorus)

namespace Micro
variable {U V P : UnitTorusOperator} {A : Hamiltonian}
  {δ c t M : ℝ} {e : UnitTorusL2} {x u v : UnitTorusDomain}


def readMode : UnitTorusOperator →L[ℝ] ℝ := Complex.reCLM.comp (channel 0 0)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
  {R S F G : Z → UnitTorusOperator}

theorem integrate_step (hR : Integrable R μ) (hS : Integrable S μ) (hF : Integrable F μ)
    (hG : Integrable G μ)
    (h : ∀ z, δ*c^2*readMode (G z) ≤ (δ+4*M)*c^2*readMode (F z) +
      (2*δ+8*M)*(readMode (R z)-c) - (2*δ+4*M)*(readMode (S z)-c)) :
    δ*c^2*readMode (∫ z, G z ∂μ) ≤ (δ+4*M)*c^2*readMode (∫ z, F z ∂μ) +
      (2*δ+8*M)*(readMode (∫ z, R z ∂μ)-c) - (2*δ+4*M)*(readMode (∫ z, S z ∂μ)-c) := by
  have hr : Integrable (fun z => readMode (R z)) μ := readMode.integrable_comp hR
  have hs : Integrable (fun z => readMode (S z)) μ := readMode.integrable_comp hS
  have hf : Integrable (fun z => readMode (F z)) μ := readMode.integrable_comp hF
  have hg : Integrable (fun z => readMode (G z)) μ := readMode.integrable_comp hG
  have hi := integral_mono (hg.const_mul (δ*c^2))
    (((hf.const_mul ((δ+4*M)*c^2)).add ((hr.sub (integrable_const c)).const_mul (2*δ+8*M))).sub
      ((hs.sub (integrable_const c)).const_mul (2*δ+4*M))) h
  rw [integral_sub'
    ((hf.const_mul ((δ+4*M)*c^2)).add ((hr.sub (integrable_const c)).const_mul (2*δ+8*M)))
    ((hs.sub (integrable_const c)).const_mul (2*δ+4*M))] at hi
  rw [integral_add' (hf.const_mul _) ((hr.sub (integrable_const c)).const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul,integral_const_mul,
    integral_sub' hr (integrable_const c),integral_sub' hs (integrable_const c),
    integral_const,measureReal_univ_eq_one,one_smul,readMode.integral_comp_comm hR,
    readMode.integral_comp_comm hS,readMode.integral_comp_comm hF,
    readMode.integral_comp_comm hG] at hi
  exact hi

theorem integrate_second (hR : Integrable R μ) (hS : Integrable S μ) (hF : Integrable F μ)
    (h : ∀ z, δ*readMode (S z) ≤ δ*c^2 + (t+2*δ*c)*(readMode (R z)-c) +
      t*c^2*readMode (F z)) :
    δ*readMode (∫ z, S z ∂μ) ≤ δ*c^2 + (t+2*δ*c)*(readMode (∫ z, R z ∂μ)-c) +
      t*c^2*readMode (∫ z, F z ∂μ) := by
  have hr : Integrable (fun z => readMode (R z)) μ := readMode.integrable_comp hR
  have hs : Integrable (fun z => readMode (S z)) μ := readMode.integrable_comp hS
  have hf : Integrable (fun z => readMode (F z)) μ := readMode.integrable_comp hF
  have hi := integral_mono (hs.const_mul δ)
    (((integrable_const (δ*c^2)).add ((hr.sub (integrable_const c)).const_mul (t+2*δ*c))).add
      (hf.const_mul (t*c^2))) h
  rw [integral_add' ((integrable_const (δ*c^2)).add
    ((hr.sub (integrable_const c)).const_mul (t+2*δ*c))) (hf.const_mul _),
    integral_add' (integrable_const _) ((hr.sub (integrable_const c)).const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul,
    integral_sub' hr (integrable_const c),
    integral_const,integral_const,measureReal_univ_eq_one,one_smul,one_smul,
    readMode.integral_comp_comm hR,readMode.integral_comp_comm hS,integral_const_mul,readMode.integral_comp_comm hF] at hi
  exact hi

end Micro
end PhiPlane
end Critical.Shield.Prescribed
