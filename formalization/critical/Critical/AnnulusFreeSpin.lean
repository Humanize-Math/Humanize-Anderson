import Critical.AnnulusInputs

/-! Rotating the complete noise record or any earlier prefix gives the
same angle derivative, with the corresponding projected observation. -/
noncomputable section
namespace Critical.Tangent
open Filter MeasureTheory ProbabilityTheory Set PAM4D TopologicalSpace
open scoped NNReal InnerProductSpace
set_option maxHeartbeats 370000

variable {Ω H : Type} [MeasurableSpace Ω] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {μ : Measure Ω} {Y N B : Ω → ℝ} {a : H} {U : Ω → H} {D : Ω → H →L[ℝ] ℝ}
local notation "γ" => gaussianReal 0 1

namespace Cylindrical

def Spin.project_motion {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {s : Tangent.Region μ Y N U} {X : Ω → E} {I : H →L[ℝ] E}
    (d : Spin s X I a) (T : E →L[ℝ] E') : Spin s (T ∘ X) (T.comp I) a where
  line := T ∘ d.line
  scalar := by
    filter_upwards [d.scalar] with b hb
    filter_upwards [hb] with t ht
    simp only [Function.comp_apply,ht,map_add,map_smul,ContinuousLinearMap.comp_apply]
  localPart := T ∘ d.localPart
  fresh := T ∘ d.fresh
  measurable := T.continuous.comp_stronglyMeasurable d.measurable
  square := by
    refine (d.square.const_mul (‖T‖^2)).mono'
      ((T.continuous.comp_stronglyMeasurable d.measurable).norm.pow _).aestronglyMeasurable ?_
    apply Filter.Eventually.of_forall
    intro x
    rw [Real.norm_of_nonneg (sq_nonneg _), ←mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm _) _
  gaussian := fun L => d.gaussian (L.comp T)
  turn := by
    filter_upwards [d.turn] with t ht
    filter_upwards [ht] with p hp
    constructor
    · simp only [Function.comp_apply,hp.1,map_add,map_sub,map_smul]
    filter_upwards [hp.2] with u hu
    simp only [Function.comp_apply,hu.1,hu.2,map_add,map_sub,map_smul,and_self]

end Cylindrical

theorem Region.primitive_against (s : Region μ Y N U) (h : s.rotate B D)
    (hm : Measurable B) (hb : Integrable (fun z => B z ^ 2) μ)
    (hi : Integrable (fun z => D z (U z)) μ)
    (hy : Integrable (fun z => Y z * B z) μ) :
    (∫ z, D z (U z) ∂μ) = ∫ z, Y z * B z ∂μ := by
  have move (F : Ω → ℝ) (hf : Integrable F μ) :
      (∫ z, F z ∂μ) = ∫ t, ∫ b, F (s.sample (b,t)) ∂s.ν ∂γ := by
    rw [← s.law.map_eq] at hf
    conv_lhs => rw [← s.law.map_eq]
    rw [integral_map s.law.measurable.aemeasurable hf.aestronglyMeasurable]
    exact integral_prod_symm _ (hf.comp_aemeasurable s.law.measurable.aemeasurable)
  rw [move _ hi,move _ hy]
  exact integral_congr_ae (s.primitive h hm hb)

end Critical.Tangent
