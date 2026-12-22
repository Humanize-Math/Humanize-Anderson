import Critical.AnnulusNorm
import Mathlib.Analysis.Convex.Integral

/-! Integer moments of the Gaussian primitive. The input need only have
the requested moment and a finite second moment. -/
noncomputable section
namespace Critical.Tangent.Turn
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped NNReal
set_option maxHeartbeats 440000

variable {α X : Type} [MeasurableSpace α] [MeasurableSpace X]
    {μ : Measure α} {ρ : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]
    {Y : α → ℝ} (r : Turn μ ρ)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (J : H →L[ℝ] Lp ℝ 2 (ρ.prod arc))


private theorem half_power (x : ℝ) (p : ℕ) :
    (x^2)^((p:ℝ)/2) = ‖x‖^p := by
  rw [← sq_abs,Real.norm_eq_abs, ←Real.rpow_natCast_mul (abs_nonneg x)]
  rw [show (↑(2:ℕ):ℝ)*((p:ℝ)/2) = (p:ℝ) by push_cast; ring,Real.rpow_natCast]

private theorem jensen_power (k : ℕ) (h₂ : 2 ≤ k) {f : X × ℝ → ℝ}
    (hi : Integrable (fun p => f p ^ 2) (ρ.prod arc))
    (hf : Integrable (fun p => ‖f p‖^k) (ρ.prod arc)) :
    (stop * ∫ p, f p ^ 2 ∂ρ.prod arc)^((k:ℝ)/2) ≤
      (stop^k / stop) * ∫ p, ‖f p‖^k ∂ρ.prod arc := by
  have hs : 0 < stop := half_pos Real.pi_pos
  have hm : (ρ.prod arc).real univ = stop := by
    rw [Measure.real,← Set.univ_prod_univ,Measure.prod_prod,measure_univ,one_mul]
    exact mass
  letI : NeZero (ρ.prod arc) := ⟨by
    intro he
    rw [he,Measure.real,Measure.coe_zero,Pi.zero_apply,ENNReal.toReal_zero] at hm
    exact hs.ne hm⟩
  let q := (k:ℝ)/2
  have hq : 1 ≤ q := by
    have hu : (2:ℝ) ≤ k := by exact_mod_cast h₂
    unfold q;linarith
  have he : (fun p => ‖f p‖^k) = (fun t : ℝ => t^q) ∘ (fun p => f p^2) := by
    funext p
    exact (half_power (f p) k).symm
  rw [he] at hf
  have hh := (convexOn_rpow hq).map_average_le
    (Real.continuous_rpow_const (zero_le_one.trans hq)).continuousOn
    isClosed_Ici (.of_forall fun p => sq_nonneg (f p)) hi hf
  simp only [average_eq,hm,smul_eq_mul] at hh
  rw [he]
  refine le_trans (b := stop^k * (stop⁻¹ * ∫ p, f p ^ 2 ∂ρ.prod arc)^q) ?_ ?_
  · have hh' := half_power stop k
    rw [Real.norm_of_nonneg hs.le] at hh'
    have hpos : 0 ≤ ∫ p, f p ^ 2 ∂ρ.prod arc := integral_nonneg (fun _ => sq_nonneg _)
    rw [←hh', ← Real.mul_rpow (sq_nonneg _) (by positivity),←mul_assoc,
      sq stop,mul_assoc stop stop stop⁻¹,mul_inv_cancel₀ hs.ne',mul_one]
  refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq ?_
  rw [div_eq_mul_inv,mul_assoc]
  rfl

theorem primitive_power [SeparableSpace (Lp ℝ 2 (ρ.prod arc))] (k : ℕ) (h₂ : 2 ≤ k)
    (hJ : ‖J‖^2 ≤ stop) (hY : Measurable Y) (hy : Integrable (fun p => Y p ^ 2) μ)
    (hk : Integrable (fun p => ‖Y p‖ ^ k) μ) :
    Integrable (fun a => ‖r.primitive J Y a‖^k) μ ∧
      (∫ a, ‖r.primitive J Y a‖^k ∂μ) ≤ stop^k * ∫ a, ‖Y a‖ ^ k ∂μ := by
  let F (a : α) := Real.sqrt (‖Y a‖^k)
  have hs : 0 < stop := half_pos Real.pi_pos
  have he : (fun p => ‖Y p‖^k) = (fun p => F p ^ 2) := by
    funext p; exact (Real.sq_sqrt (by positivity : 0 ≤ ‖Y p‖^k)).symm
  rw [he] at hk ⊢
  have hm : Measurable F := (hY.norm.pow_const k).sqrt
  have hp := r.pull_square hm hk
  let C := stop^k / stop
  have hd := hp.integral_prod_left.const_mul C
  have hb : ∀ᵐ a ∂μ, ‖r.primitive J Y a‖^k ≤ C * ∫ p, r.pull F a p ^ 2 ∂ρ.prod arc := by
    filter_upwards [r.section_mem hY hy,hp.prod_right_ae] with a ha h
    have hx := half_power ‖r.primitive J Y a‖ k
    rw [Real.norm_of_nonneg (norm_nonneg _)] at hx
    rw [←hx]
    refine (Real.rpow_le_rpow (sq_nonneg _) ((r.point J ha).trans
      (mul_le_mul_of_nonneg_right hJ (integral_nonneg fun _ => sq_nonneg _))) (by positivity)).trans ?_
    have he' : (fun p => r.pull F a p ^ 2) = (fun p => ‖r.pull Y a p‖^k) := by
      funext p; exact Real.sq_sqrt (by positivity : 0 ≤ ‖r.pull Y a p‖^k)
    have h' : Integrable (fun p => r.pull F a p ^ 2) (ρ.prod arc) := h
    rw [he'] at h' ⊢
    exact jensen_power k h₂ ((memLp_two_iff_integrable_sq ha.aestronglyMeasurable).mp ha) h'
  have hi : Integrable (fun a => ‖r.primitive J Y a‖^k) μ :=
    hd.mono' ((r.measurable_primitive J hY hy).norm.pow _)
      (hb.mono fun _ ha => by rw [Real.norm_of_nonneg (by positivity)]; exact ha)
  refine ⟨hi,(integral_mono_ae hi hd hb).trans_eq ?_⟩
  rw [integral_const_mul,r.pull_integral hm hk,← mul_assoc,div_mul_cancel₀ _ hs.ne']

end Critical.Tangent.Turn


