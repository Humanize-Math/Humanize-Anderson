import Critical.AnnulusFreeSpin
import Critical.AnnulusTests

/-! The local primitive and bounded scalar observations are paired
without a factor from the complementary white noise coordinate. -/
noncomputable section
namespace Critical.Tangent
open Filter MeasureTheory ProbabilityTheory Set PAM4D TopologicalSpace
open scoped NNReal InnerProductSpace
set_option maxHeartbeats 320000

variable {Ω H : Type} [MeasurableSpace Ω] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {μ : Measure Ω} {Y N B : Ω → ℝ} {a : H} {U : Ω → H} {D : Ω → H →L[ℝ] ℝ}
local notation "γ" => gaussianReal 0 1

namespace Region

variable (s : Region μ Y N U) {K : ℝ}

theorem integrated_motion (hr : s.Regular) : Integrable U μ := by
  letI := hr.2.2.2
  let v := s.r.primitive (Turn.stamp s.W) s.y
  have hp := s.r.measurable_primitive (Turn.stamp s.W) s.measurable s.second
  have hh : Integrable v s.ν := ((memLp_two_iff_integrable_sq_norm hp).mpr
    (s.r.second (Turn.stamp s.W) (Turn.stamp_norm s.W) s.measurable s.second).1).integrable
      (by norm_num)
  have he := (s.includeLocal.integrable_comp hh).norm.mul_prod
    (integrable_const (μ:=γ) (1:ℝ))
  apply (s.law.integrable_comp hr.2.2.1).mp
  refine he.mono' (hr.2.2.1.comp_measurePreserving s.law) ?_
  filter_upwards [s.representation] with p h
  change ‖U (s.sample p)‖ ≤ ‖s.includeLocal (v p.1)‖ * 1
  rw [h,mul_one]

theorem unweighted [IsFiniteMeasure μ] (hr : s.Regular)
    (hc : Functional μ B D K) (h : s.rotate B D) :
    Integrable (fun z => D z (U z)) μ ∧ Integrable (fun z => Y z * B z) μ ∧
    (∫ z, D z (U z) ∂μ) = ∫ z, Y z * B z ∂μ := by
  have hi : Integrable (fun z => D z (U z)) μ :=
    ((s.integrated_motion hr).norm.const_mul K).mono' (hc.apply hr.2.2.1)
      (hc.point.mono fun z hz => hz (U z))
  obtain ⟨M,hM⟩ := hc.bounded
  have hy : Integrable (fun z => Y z * B z) μ := by
    refine ((s.weight hr.1).norm.mul_const M).mono'
      (hr.1.mul hc.measurable).aestronglyMeasurable ?_
    filter_upwards [hM] with z hz
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left hz (norm_nonneg _)
  exact ⟨hi,hy,s.primitive_against h hc.measurable hc.square hi hy⟩

end Region
end Critical.Tangent
