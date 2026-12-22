import Critical.ContactTailPrice
import Critical.ContactStationaryField

/-! A moment estimate without spatial weights can be combined with
the resolvent decay. The split in this proof is deterministic and
uses no information on probabilities of exceptional events. -/
noncomputable section
namespace Critical.Stay.Source
open PAM4D FixedMass MeasureTheory Filter Topology ShortTest.ShortAt EndpointKernel
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 370000
set_option maxRecDepth 2200

def factor (g : ℝ) := (g⁻¹)^(1/128:ℝ)

variable {Ω : Type*} [MeasurableSpace Ω] {Q : ProbabilityMeasure Ω}
  {F : Ω → Edge → ℂ} {g U w K : ℝ}

theorem factor_sq (hg : 0 < g) : factor g^2 = lossFactor g := by
  rw [factor,lossFactor,← Real.rpow_mul_natCast (inv_nonneg.mpr hg.le)]
  norm_num

theorem factor_cancel (hg : 0 < g) : factor g ^ 128 * g = 1 := by
  rw [factor,← Real.rpow_mul_natCast (inv_nonneg.mpr hg.le)]
  norm_num [hg.ne']

theorem uniform_moment (h : StationaryField Q F) (p : Edge) :
    (∫ z, ‖F z p‖^58 ∂(Q : Measure Ω)) =
      ∫ z, ‖F z (0,p.2-p.1)‖^58 ∂(Q : Measure Ω) := by
  obtain ⟨π,hl,hr,ht⟩ := h.coupling p.1
  have hm (r : Edge) : Measurable (fun z => ‖F z r‖^58) := (h.measured _).norm.pow_const _
  refine ((congrArg (fun μ => ∫ z, ‖F z p‖^58 ∂μ) hr.symm).trans
    (integral_map measurable_snd.aemeasurable (hm p).aestronglyMeasurable)).trans ?_
  refine Eq.trans ?_ ((integral_map measurable_fst.aemeasurable
    (hm (0,p.2-p.1)).aestronglyMeasurable).symm.trans
      (congrArg (fun μ => ∫ z, ‖F z (0,p.2-p.1)‖^58 ∂μ) hl))
  apply integral_congr_ae
  filter_upwards [ht] with x hx
  have he := hx (0,p.2-p.1)
  simp only [move,add_zero,add_sub_cancel,Prod.mk.eta] at he
  rw [he]

private theorem far_power {t : ℝ} (ht : 0 ≤ t) (hg : 0 < g) (hs : g ≤ 1)
    (h : t * factor g ≤ 1) : t^129 ≤ 2*lossFactor g*t*g := by
  have hc : t^128 ≤ g := by
    have hu : (t*factor g)^128 ≤ 1 := pow_le_one₀ (mul_nonneg ht (by unfold factor; positivity)) h
    rw [mul_pow] at hu
    have he := mul_le_mul_of_nonneg_right hu hg.le
    rwa [mul_assoc,factor_cancel hg,mul_one,one_mul] at he
  rw [pow_succ,mul_assoc (2*lossFactor g),mul_comm t g]
  exact (mul_le_mul_of_nonneg_right hc ht).trans (le_mul_of_one_le_left (by positivity)
    (by linarith only [loss_ge_one hg hs]))

theorem moment_interpolate (hw : 0 < w) (hg : 0 < g) (hs : g ≤ 1) (hu : 1 ≤ U)
    (h : StationaryField Q F)
    (hb : ∀ z p, ‖F z p‖ ≤ U/w^4 * decay w 16 p.1 p.2 ^ 129)
    (hm : ∀ x, (∫ z, ‖F z (0,x)‖^58 ∂(Q : Measure Ω)) ≤ (factor g*g/w^4)^58)
    (p : Edge) :
    (∫ z, ‖F z p‖^58 ∂(Q : Measure Ω)) ≤ (2*lossFactor g*majorant w U p*g)^58 := by
  let t := decay w 16 p.1 p.2
  have ht : 0 < t := decay_pos hw _ _ _
  have hp : 0 < U := zero_lt_one.trans_le hu
  have hf : 0 < factor g := by unfold factor; positivity
  by_cases he : t * factor g ≤ 1
  · let D := U/w^4*t^129
    have hi : Integrable (fun z => ‖F z p‖^58) (Q : Measure Ω) := by
      refine (integrable_const (D^58)).mono' ((h.measured _).norm.pow_const 58).aestronglyMeasurable ?_
      exact .of_forall fun z => by
        rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg (F z p)) 58)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hb z p) _
    refine (integral_mono hi (integrable_const (D^58)) (fun z =>
      pow_le_pow_left₀ (norm_nonneg _) (hb z p) _)).trans ?_
    rw [integral_const,measureReal_univ_eq_one,one_smul]
    apply pow_le_pow_left₀ (by unfold D; positivity)
    exact (mul_le_mul_of_nonneg_left (far_power ht.le hg hs he)
      (by positivity : 0 ≤ U/w^4)).trans_eq (by unfold majorant t; ring)
  rw [uniform_moment h p]
  refine (hm _).trans (pow_le_pow_left₀ (by positivity) ?_ _)
  have he' : 1 ≤ 2*U*(t*factor g) := one_le_mul_of_one_le_of_one_le
    (by linarith only [hu]) (le_of_not_ge he)
  rw [← factor_sq hg]
  exact (le_mul_of_one_le_right (by positivity : 0 ≤ factor g*g/w^4) he').trans_eq
    (by unfold majorant t; ring)

end Critical.Stay.Source
