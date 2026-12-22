import Critical.AnnulusSensor

noncomputable section
namespace Critical.Tangent
open Topology Filter MeasureTheory ProbabilityTheory Set PAM4D TopologicalSpace
open scoped NNReal InnerProductSpace
set_option maxHeartbeats 230000

variable {Ω H : Type} [MeasurableSpace Ω] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {μ : Measure Ω} {Y N B : Ω → ℝ} {h : H} {V : Ω → H} {D : Ω → H →L[ℝ] ℝ}
local notation "γ" => gaussianReal 0 1



variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : Ω → E} {d : Ω → E →L[ℝ] ℝ}

namespace Sensor
variable (c : Sensor v B d)
include c

theorem measurable (hv : StronglyMeasurable v) : Measurable B := by
  obtain ⟨K,f,hf,he⟩ := c.representative
  have hh : B = f ∘ v := funext fun z => (c.actual z).symm.trans (he (mem_range_self _))
  rw [hh]
  exact (hf.continuous.comp_stronglyMeasurable hv).measurable

theorem measured (hv : StronglyMeasurable v) : StronglyMeasurable d := by
  have hf : Continuous (fun x : range v => fderiv ℝ c.read x.val) := by
    refine continuousOn_iff_continuous_restrict.mp ?_
    rintro _ ⟨z,rfl⟩
    exact ((c.smooth z).fderiv_right (m:=0) (by simp)).continuousAt.continuousWithinAt
  have hh : StronglyMeasurable (rangeFactorization v) :=
    (Embedding.comp_stronglyMeasurable_iff Topology.IsEmbedding.subtypeVal).mp hv
  have he : (fun x : range v => fderiv ℝ c.read x.val) ∘ rangeFactorization v = d :=
    funext fun z => (c.derivative z).fderiv
  rw [← he]
  exact hf.comp_stronglyMeasurable hh

theorem functional (hv : StronglyMeasurable v) {L : Ω → H →L[ℝ] E}
    (hL : AEStronglyMeasurable L μ) {K M : ℝ} (hd : ∀ z, ‖d z‖ ≤ K)
    (hl : ∀ᵐ z ∂μ, ‖L z‖ ≤ M) :
    Functional μ B (fun z => (d z).comp (L z)) (K*M) := by
  refine ⟨c.measurable hv,?_,?_,?_⟩
  · obtain ⟨A,hA⟩ := c.bound
    exact ⟨A,.of_forall hA⟩
  · have hc : Continuous (fun p : (E →L[ℝ] ℝ) × (H →L[ℝ] E) => p.1.comp p.2) :=
      continuous_fst.clm_comp continuous_snd
    exact hc.comp_aestronglyMeasurable ((c.measured hv).aestronglyMeasurable.prodMk hL)
  · filter_upwards [hl] with z hz
    exact ((d z).opNorm_comp_le (L z)).trans (mul_le_mul (hd z) hz (norm_nonneg _)
      ((norm_nonneg _).trans (hd z)))

end Sensor
end Critical.Tangent
