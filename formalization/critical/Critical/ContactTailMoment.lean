import Critical.ContactEnvelope

/-! A single exceedance probability suffices for the high-moment
part of the interior comparison. No independence is required. -/
noncomputable section
namespace Critical.Stay.Source
open PAM4D FixedMass MeasureTheory Filter
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxRecDepth 2200
set_option maxHeartbeats 370000

variable {Ω : Type*} [MeasurableSpace Ω] {Q : ProbabilityMeasure Ω}
  {F : Ω → ℂ} {g H U : ℝ}

theorem moment58 (hm : Measurable F) (hu : 0 ≤ U) (hg : 0 ≤ g) (hh : 1 ≤ H)
    (hb : ∀ z, ‖F z‖ ≤ U)
    (he : (Q : Measure Ω).real {z | H*g*U < ‖F z‖} ≤ g^58) :
    (∫ z, ‖F z‖^58 ∂(Q : Measure Ω)) ≤ (2*H*U*g)^58 := by
  let E := {z | H*g*U < ‖F z‖}
  have hm' : MeasurableSet E := measurableSet_lt measurable_const hm.norm
  let μ := (Q : Measure Ω)
  have hi : Integrable (fun z => ‖F z‖^58) μ := by
    refine (integrable_const (U^58)).mono' (hm.norm.pow_const 58).aestronglyMeasurable ?_
    exact .of_forall fun z => by
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg (F z)) 58)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hb z) _
  have hp := zero_lt_one.trans_le hh
  have ha := (integrable_const (μ := μ) ((H*g*U)^58))
  have he' := (integrable_const (μ := μ) (U^58)).indicator hm'
  have h₀ : (∫ z, ‖F z‖^58 ∂μ) ≤
      ∫ z, (H*g*U)^58 + E.indicator (fun _ => U^58) z ∂μ := by
    apply integral_mono hi (ha.add he')
    intro z
    change ‖F z‖^58 ≤ (H*g*U)^58 + E.indicator (fun _ => U^58) z
    by_cases hz : z ∈ E
    · rw [Set.indicator_of_mem hz]
      exact (pow_le_pow_left₀ (norm_nonneg _) (hb z) _).trans
        (le_add_of_nonneg_left (pow_nonneg (by positivity) _))
    · rw [Set.indicator_of_not_mem hz,add_zero]
      exact pow_le_pow_left₀ (norm_nonneg _) (le_of_not_gt hz) _
  rw [integral_add ha he',integral_const,measureReal_univ_eq_one,one_smul,
    integral_indicator hm',setIntegral_const,smul_eq_mul] at h₀
  have hs : μ.real E * U^58 ≤ (H*g*U)^58 := by
    refine (mul_le_mul_of_nonneg_right he (pow_nonneg hu 58)).trans ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hg hh) hu) _
  rw [show 2*H*U*g = 2*(H*g*U) by ring,mul_pow]
  exact h₀.trans ((add_le_add le_rfl hs).trans (by
    rw [← two_mul]
    exact mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg (by positivity) _)))

end Critical.Stay.Source
