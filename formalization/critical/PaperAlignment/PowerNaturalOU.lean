import Critical.AnnulusNorm
import Mathlib.Analysis.Convex.Integral

/-! Real moments of the Gaussian primitive. The input need only have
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


private theorem half_real_power (x : ℝ) (p : ℝ) :
    (x^2)^((p:ℝ)/2) = ‖x‖^p := by
  rw [← sq_abs,Real.norm_eq_abs, ←Real.rpow_natCast_mul (abs_nonneg x)]
  rw [show (↑(2:ℕ):ℝ)*(p/2) = p by push_cast; ring]

private theorem jensen_real_power (k : ℝ) (h₂ : 2 ≤ k) {f : X × ℝ → ℝ}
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
  let q := k/2
  have hq : 1 ≤ q := by
    unfold q;linarith
  have he : (fun p => ‖f p‖^k) = (fun t : ℝ => t^q) ∘ (fun p => f p^2) := by
    funext p
    exact (half_real_power (f p) k).symm
  rw [he] at hf
  have hh := (convexOn_rpow hq).map_average_le
    (Real.continuous_rpow_const (zero_le_one.trans hq)).continuousOn
    isClosed_Ici (.of_forall fun p => sq_nonneg (f p)) hi hf
  simp only [average_eq,hm,smul_eq_mul] at hh
  rw [he]
  refine le_trans (b := stop^k * (stop⁻¹ * ∫ p, f p ^ 2 ∂ρ.prod arc)^q) ?_ ?_
  · have hh' := half_real_power stop k
    rw [Real.norm_of_nonneg hs.le] at hh'
    have hpos : 0 ≤ ∫ p, f p ^ 2 ∂ρ.prod arc := integral_nonneg (fun _ => sq_nonneg _)
    rw [←hh', ← Real.mul_rpow (sq_nonneg _) (by positivity),←mul_assoc,
      sq stop,mul_assoc stop stop stop⁻¹,mul_inv_cancel₀ hs.ne',mul_one]
  refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq ?_
  rw [div_eq_mul_inv,mul_assoc]
  rfl

theorem primitive_real_power [SeparableSpace (Lp ℝ 2 (ρ.prod arc))] (k : ℝ) (h₂ : 2 ≤ k)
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
    have hx := half_real_power ‖r.primitive J Y a‖ k
    rw [Real.norm_of_nonneg (norm_nonneg _)] at hx
    rw [←hx]
    refine (Real.rpow_le_rpow (sq_nonneg _) ((r.point J ha).trans
      (mul_le_mul_of_nonneg_right hJ (integral_nonneg fun _ => sq_nonneg _))) (by positivity)).trans ?_
    have he' : (fun p => r.pull F a p ^ 2) = (fun p => ‖r.pull Y a p‖^k) := by
      funext p; exact Real.sq_sqrt (by positivity : 0 ≤ ‖r.pull Y a p‖^k)
    have h' : Integrable (fun p => r.pull F a p ^ 2) (ρ.prod arc) := h
    rw [he'] at h' ⊢
    exact jensen_real_power k h₂ ((memLp_two_iff_integrable_sq ha.aestronglyMeasurable).mp ha) h'
  have hi : Integrable (fun a => ‖r.primitive J Y a‖^k) μ :=
    hd.mono' (((r.measurable_primitive J hY hy).norm.aemeasurable.pow_const k).aestronglyMeasurable)
      (hb.mono fun _ ha => by rw [Real.norm_of_nonneg (by positivity)]; exact ha)
  refine ⟨hi,(integral_mono_ae hi hd hb).trans_eq ?_⟩
  rw [integral_const_mul,r.pull_integral hm hk,← mul_assoc,div_mul_cancel₀ _ hs.ne']

/-- The Ornstein–Uhlenbeck primitive bound at the very same real order,
including orders between two adjacent integers. -/
theorem T_OU_real [SeparableSpace (Lp ℝ 2 (ρ.prod arc))] {p : ℝ} (h₂ : 2 ≤ p)
    (hJ : ‖J‖^2 ≤ stop) (hY : Measurable Y) (hp : MemLp Y (ENNReal.ofReal p) μ) :
    MemLp (r.primitive J Y) (ENNReal.ofReal p) μ ∧
    eLpNorm (r.primitive J Y) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (Real.pi/2) * eLpNorm Y (ENNReal.ofReal p) μ := by
  have hp₀ : 0 < p := by linarith
  have he : (2:ENNReal) ≤ ENNReal.ofReal p := by
    simpa using ENNReal.ofReal_le_ofReal h₂
  have hy := (memLp_two_iff_integrable_sq hp.1).mp (hp.mono_exponent he)
  have hn := (ENNReal.ofReal_pos.mpr hp₀).ne'
  have hf : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hto := ENNReal.toReal_ofReal hp₀.le
  have hk := (integrable_norm_rpow_iff hp.1 hn hf).mpr hp
  rw [hto] at hk
  obtain ⟨hi,hb⟩ := r.primitive_real_power J p h₂ hJ hY hy hk
  have hm := r.measurable_primitive J hY hy
  have hu : MemLp (r.primitive J Y) (ENNReal.ofReal p) μ := by
    apply (integrable_norm_rpow_iff hm hn hf).mp
    rwa [hto]
  refine ⟨hu,?_⟩
  rw [hu.eLpNorm_eq_integral_rpow_norm hn hf,hp.eLpNorm_eq_integral_rpow_norm hn hf,hto]
  have hs : 0 < stop := half_pos Real.pi_pos
  have hI : 0 ≤ ∫ a, ‖Y a‖^p ∂μ := integral_nonneg (fun _ => by positivity)
  rw [←ENNReal.ofReal_mul (half_pos Real.pi_pos).le]
  apply ENNReal.ofReal_le_ofReal
  refine (Real.rpow_le_rpow (integral_nonneg (fun _ => by positivity)) hb (by positivity)).trans_eq ?_
  rw [Real.mul_rpow (by positivity) hI,←Real.rpow_mul hs.le,mul_inv_cancel₀ hp₀.ne',Real.rpow_one] <;> rfl

end Critical.Tangent.Turn


