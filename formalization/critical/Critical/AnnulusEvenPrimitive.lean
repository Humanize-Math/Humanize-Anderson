import Critical.AnnulusNorm
import Mathlib.Analysis.Convex.Integral

/-! Even moments of the Gaussian primitive. The input need only have
the requested moment and a finite second moment. -/
noncomputable section
namespace Critical.Tangent.Turn
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped NNReal
set_option maxHeartbeats 165000

variable {α X : Type} [MeasurableSpace α] [MeasurableSpace X]
    {μ : Measure α} {ρ : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]
    {Y : α → ℝ} (r : Turn μ ρ)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (J : H →L[ℝ] Lp ℝ 2 (ρ.prod arc))

private theorem jensen_even (k : ℕ) {f : X × ℝ → ℝ}
    (hi : Integrable (fun p => f p ^ 2) (ρ.prod arc))
    (hf : Integrable (fun p => (f p ^ k) ^ 2) (ρ.prod arc)) :
    (stop * ∫ p, f p ^ 2 ∂ρ.prod arc)^k ≤
      (stop^(2*k) / stop) * ∫ p, (f p ^ k)^2 ∂ρ.prod arc := by
  have hs : 0 < stop := half_pos Real.pi_pos
  have hm : (ρ.prod arc).real univ = stop := by
    rw [Measure.real,← Set.univ_prod_univ,Measure.prod_prod,measure_univ,one_mul]
    exact mass
  letI : NeZero (ρ.prod arc) := ⟨by
    intro he
    rw [he,Measure.real,Measure.coe_zero,Pi.zero_apply,ENNReal.toReal_zero] at hm
    exact hs.ne hm⟩
  have he : (fun p => (f p ^ k)^2) = (fun t : ℝ => t^k) ∘ (fun p => f p^2) := by
    funext p
    rw [Function.comp_apply,←pow_mul,←pow_mul,mul_comm]
  rw [he] at hf
  have hh := (convexOn_pow k).map_average_le (continuous_id.pow k).continuousOn
    isClosed_Ici (.of_forall fun p => sq_nonneg (f p)) hi hf
  simp only [average_eq,hm,smul_eq_mul] at hh
  rw [he]
  refine le_trans (b := stop^(2*k) * (stop⁻¹ * ∫ p, f p ^ 2 ∂ρ.prod arc)^k) ?_ ?_
  · rw [pow_mul,←mul_pow,←mul_assoc,sq stop,mul_assoc stop stop stop⁻¹,mul_inv_cancel₀ hs.ne',mul_one]
  refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq ?_
  rw [div_eq_mul_inv,mul_assoc]
  rfl

theorem primitive_even [SeparableSpace (Lp ℝ 2 (ρ.prod arc))] (k : ℕ)
    (hJ : ‖J‖^2 ≤ stop) (hY : Measurable Y) (hy : Integrable (fun p => Y p ^ 2) μ)
    (hk : Integrable (fun p => Y p ^ (2*k)) μ) :
    Integrable (fun a => ‖r.primitive J Y a‖^(2*k)) μ ∧
      (∫ a, ‖r.primitive J Y a‖^(2*k) ∂μ) ≤ stop^(2*k) * ∫ a, Y a ^ (2*k) ∂μ := by
  let F (a : α) := Y a ^ k
  have hs : 0 < stop := half_pos Real.pi_pos
  have he : (fun p => Y p ^ (2*k)) = (fun p => F p ^ 2) := by
    funext p
    rw [mul_comm,pow_mul]
  rw [he] at hk ⊢
  have hm : Measurable F := hY.pow_const _
  have hp := r.pull_square hm hk
  let C := stop^(2*k) / stop
  have hd := hp.integral_prod_left.const_mul C
  have hb : ∀ᵐ a ∂μ, ‖r.primitive J Y a‖^(2*k) ≤ C * ∫ p, r.pull F a p ^ 2 ∂ρ.prod arc := by
    filter_upwards [r.section_mem hY hy,hp.prod_right_ae] with a ha h
    rw [pow_mul]
    refine (pow_le_pow_left₀ (sq_nonneg _) ((r.point J ha).trans
      (mul_le_mul_of_nonneg_right hJ (integral_nonneg fun _ => sq_nonneg _))) k).trans ?_
    exact jensen_even k ((memLp_two_iff_integrable_sq ha.aestronglyMeasurable).mp ha) h
  have hi : Integrable (fun a => ‖r.primitive J Y a‖^(2*k)) μ :=
    hd.mono' ((r.measurable_primitive J hY hy).norm.pow _)
      (hb.mono fun _ ha => by rw [Real.norm_of_nonneg (by positivity)]; exact ha)
  refine ⟨hi,(integral_mono_ae hi hd hb).trans_eq ?_⟩
  rw [integral_const_mul,r.pull_integral hm hk,← mul_assoc,div_mul_cancel₀ _ hs.ne']

end Critical.Tangent.Turn
