import PaperAlignment.CommonPrescribedDominated

noncomputable section
namespace Critical.Shield.Prescribed
open MeasureTheory Set Real
set_option maxHeartbeats 550000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]

theorem exceptional_cost {F : Z → ℝ} {S : Set Z} {K n c : ℝ} (hi : Integrable F μ)
    (hj : Integrable (fun z => F z ^ 2) μ)
    (hF : (∫ z, F z ^ 2 ∂μ) ≤ exp (K*n))
    (hS : μ.real S ≤ exp (-(K+2*c)*n)) :
    (∫ z in S, F z ∂μ) ≤ exp (-c*n) := by
  let a := exp ((K+c)*n)
  have ha : 0 < a := exp_pos _
  have hu : ∀ z, 2 * F z ≤ a + F z ^ 2 / a := by
    intro z
    rw [← sub_le_iff_le_add', le_div_iff₀ ha]
    nlinarith only [sq_nonneg (F z-a)]
  have he : μ.real S * a ≤ exp (-c*n) := by
    refine (mul_le_mul_of_nonneg_right hS ha.le).trans_eq ?_
    unfold a
    rw [← exp_add]
    congr 1
    ring
  have hf : (∫ z in S, F z ^ 2 ∂μ) / a ≤ exp (-c*n) := by
    rw [div_le_iff₀ ha]
    refine ((setIntegral_le_integral hj (.of_forall fun _ => sq_nonneg _)).trans hF).trans_eq ?_
    unfold a
    rw [← exp_add]
    congr 1
    ring
  have hc : Integrable (fun _ : Z => a) (μ.restrict S) := integrable_const _
  have hd : Integrable (fun z => F z ^ 2 / a) (μ.restrict S) := hj.integrableOn.div_const _
  have hh := integral_mono (hi.integrableOn.const_mul (2:ℝ)) (hc.add hd) hu
  simp only [Pi.add_apply,integral_const_mul,integral_add hc hd,setIntegral_const,smul_eq_mul,
    integral_div] at hh
  linarith only [hh,he,hf]

#print axioms exceptional_cost
end Critical.Shield.Prescribed
