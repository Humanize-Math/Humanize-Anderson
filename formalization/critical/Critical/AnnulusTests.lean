import Critical.AnnulusMixed

noncomputable section
namespace Critical.Tangent
open Filter MeasureTheory ProbabilityTheory Set PAM4D TopologicalSpace
open scoped NNReal InnerProductSpace
set_option maxHeartbeats 230000

variable {Ω H : Type} [MeasurableSpace Ω] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {μ : Measure Ω} {Y N B : Ω → ℝ} {h : H} {V : Ω → H} {D : Ω → H →L[ℝ] ℝ}
local notation "γ" => gaussianReal 0 1



structure Functional (μ : Measure Ω) (B : Ω → ℝ) (D : Ω → H →L[ℝ] ℝ) (K : ℝ) : Prop where
  measurable : Measurable B
  bounded : ∃ M : ℝ, ∀ᵐ z ∂μ, ‖B z‖ ≤ M
  derivative : AEStronglyMeasurable D μ
  upper : ∀ᵐ z ∂μ, ‖D z‖ ≤ K

variable {K : ℝ}

namespace Functional
variable (b : Functional μ B D K)

include b in
theorem apply {F : Ω → H} (hf : AEStronglyMeasurable F μ) :
    AEStronglyMeasurable (fun z => D z (F z)) μ := by
  have hc : Continuous (fun p : (H →L[ℝ] ℝ) × H => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  exact hc.comp_aestronglyMeasurable (b.derivative.prodMk hf)

include b in
theorem point : ∀ᵐ z ∂μ, ∀ v, ‖D z v‖ ≤ K*‖v‖ :=
  b.upper.mono fun z hz v => ((D z).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right hz (norm_nonneg _))

include b in
theorem fixed [IsFiniteMeasure μ] (h : H) :
    Integrable (fun z => D z h) μ :=
  (integrable_const (K*‖h‖)).mono' (b.apply aestronglyMeasurable_const)
    (b.point.mono fun _ hz => hz h)

include b in
theorem square [IsFiniteMeasure μ] : Integrable (fun z => B z ^ 2) μ := by
  obtain ⟨M,hM⟩ := b.bounded
  exact (memLp_two_iff_integrable_sq b.measurable.aestronglyMeasurable).mp
    (MemLp.of_bound b.measurable.aestronglyMeasurable M hM)

end Functional

namespace Region
variable (s : Region μ Y N V) [IsFiniteMeasure μ]

def slot (hr : s.Regular) (hc : Functional μ B D K)
    (hl : s.Shift B D h) (ho : s.rotate B D) :
    Slice μ B Y N (fun z => D z h) (fun z => D z (V z)) := by
  refine s.slice hl ho hc.measurable hc.square (hc.fixed h) ?_ ?_ ?_
  · obtain ⟨M,hM⟩ := hc.bounded
    refine ((s.mixed hr.1 hr.2.1).norm.mul_const M).mono'
      (hr.2.1.mul (hr.1.mul hc.measurable)).aestronglyMeasurable ?_
    filter_upwards [hM] with z hz
    rw [← mul_assoc,norm_mul]
    exact mul_le_mul_of_nonneg_left hz (norm_nonneg _)
  · refine ((s.weight hr.1).norm.mul_const (K*‖h‖)).mono'
      (hr.1.aestronglyMeasurable.mul (hc.fixed h).aestronglyMeasurable) ?_
    filter_upwards [hc.point] with z hz
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hz h) (norm_nonneg _)
  · refine ((s.normalized hr).const_mul K).mono'
      (hr.2.1.aestronglyMeasurable.mul (hc.apply hr.2.2.1)) ?_
    filter_upwards [hc.point] with z hz
    rw [norm_mul,Real.norm_eq_abs,mul_left_comm K]
    exact mul_le_mul_of_nonneg_left (hz _) (abs_nonneg _)

end Region
end Critical.Tangent
