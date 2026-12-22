import Critical.AnnulusEvenSums


noncomputable section
namespace Critical.Tangent.Even
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal
set_option maxHeartbeats 175000

variable {α H G : Type*} [MeasurableSpace α] [NormedAddCommGroup H] [NormedAddCommGroup G]
  {μ : Measure α} {p : ℕ} {f : α → H} {g : α → G} {B C : ℝ}

namespace Bound

variable {Γ : Type*} [MeasurableSpace Γ] {ρ : Measure Γ} [IsFiniteMeasure ρ]
    [IsFiniteMeasure μ]


private theorem integrate_power {F : α × Γ → H} {D : ℝ}
    (hm : AEStronglyMeasurable F (μ.prod ρ))
    (hf : ∀ t, Integrable (fun z => ‖F (z,t)‖^p) μ)
    (hg : ∀ t, (∫ z, ‖F (z,t)‖^p ∂μ) ≤ D) :
    Integrable (fun q => ‖F q‖^p) (μ.prod ρ) ∧
    (∫ q, ‖F q‖^p ∂μ.prod ρ) ≤ ρ.real univ*D := by
  let G (q : α × Γ) := ‖F q‖^p
  have ha : AEStronglyMeasurable G (μ.prod ρ) := hm.norm.pow p
  have hi : Integrable G (μ.prod ρ) := by
    refine (integrable_prod_iff' ha).mpr ⟨.of_forall hf,?_⟩
    refine (integrable_const D).mono' ha.norm.prod_swap.integral_prod_right' ?_
    filter_upwards with t
    have hu : ∀ z, ‖G (z,t)‖ = G (z,t) := fun z =>
      Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) p)
    simp only [hu]
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => pow_nonneg (norm_nonneg _) p))]
    exact hg t
  refine ⟨hi,?_⟩
  rw [integral_prod_symm _ hi]
  refine (integral_mono hi.integral_prod_right (integrable_const _) hg).trans_eq ?_
  rw [integral_const,smul_eq_mul]

private theorem rms_jensen {f : Γ → H} (hp : p ≠ 0)
    (hf : Integrable (fun t => ‖f t‖^2) ρ) (hh : Integrable (fun t => ‖f t‖^(2*p)) ρ) :
    ‖Real.sqrt (∫ t, ‖f t‖^2 ∂ρ)‖^(2*p) ≤
      ((ρ.real univ)^p / ρ.real univ) * ∫ t, ‖f t‖^(2*p) ∂ρ := by
  by_cases hn : ρ = 0
  · simp [hn,hp]
  letI : NeZero ρ := ⟨hn⟩
  have hρ : 0 < ρ.real univ :=
    ENNReal.toReal_pos (NeZero.ne _) (measure_ne_top _ _)
  have he : (fun t => ‖f t‖^(2*p)) = (fun q : ℝ => q^p) ∘ (fun t => ‖f t‖^2) :=
    funext fun _ => pow_mul _ _ _
  rw [he] at hh
  have ha := (convexOn_pow p).map_average_le (continuous_id.pow p).continuousOn
    isClosed_Ici (.of_forall fun t => sq_nonneg ‖f t‖) hf hh
  simp only [average_eq,smul_eq_mul] at ha
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),pow_mul,
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),he]
  refine le_trans (b:=(ρ.real univ)^p*( (ρ.real univ)⁻¹ * ∫ t, ‖f t‖^2 ∂ρ)^p) ?_ ?_
  · rw [←mul_pow,←mul_assoc,mul_inv_cancel₀ hρ.ne',one_mul]
  exact (mul_le_mul_of_nonneg_left ha (by positivity)).trans_eq (by
    rw [div_eq_mul_inv,mul_assoc]; rfl)

theorem rms {F : α × Γ → H} (hp : p ≠ 0) (hb : 0 ≤ B)
    (hm : AEStronglyMeasurable F (μ.prod ρ))
    (hf : ∀ t, Bound μ (2*p) (fun z => F (z,t)) B) :
    Bound μ (2*p) (fun z => Real.sqrt (∫ t, ‖F (z,t)‖^2 ∂ρ)) (Real.sqrt (ρ.real univ) * B) := by
  have hn := mul_ne_zero (by decide : (2:ℕ) ≠ 0) hp
  obtain ⟨hi,he⟩ := integrate_power (p:=2*p) hm
    (fun t => (hf t).mem.integrable_norm_pow hn) (fun t => (hf t).moment hn)
  have hi₂ : Integrable (fun q => ‖F q‖^2) (μ.prod ρ) := by
    refine ((integrable_const (1:ℝ)).add hi).mono' (hm.norm.pow 2) ?_
    filter_upwards with z
    rw [Pi.add_apply,Real.norm_of_nonneg (sq_nonneg _)]
    by_cases h : ‖F z‖ ≤ 1
    · exact (pow_le_one₀ (norm_nonneg _) h).trans (le_add_of_nonneg_right
        (pow_nonneg (norm_nonneg _) _))
    exact (pow_le_pow_right₀ (le_of_not_ge h) (by omega : 2 ≤ 2*p)).trans
      (le_add_of_nonneg_left zero_le_one)
  have hme : AEStronglyMeasurable (fun z => Real.sqrt (∫ t, ‖F (z,t)‖^2 ∂ρ)) μ :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hi₂.1.integral_prod_right'
  have hu : ∀ᵐ z ∂μ, ‖Real.sqrt (∫ t, ‖F (z,t)‖^2 ∂ρ)‖^(2*p) ≤
      ((ρ.real univ)^p / ρ.real univ) * ∫ t, ‖F (z,t)‖^(2*p) ∂ρ :=
    (hi₂.prod_right_ae.and hi.prod_right_ae).mono fun _ hz => rms_jensen hp hz.1 hz.2
  have ha := hi.integral_prod_left.const_mul ((ρ.real univ)^p / ρ.real univ)
  have hg := ha.mono' (hme.norm.pow (2*p)) (hu.mono fun _ hz => by
    rw [Pi.pow_apply,Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
    exact hz)
  refine of_moment hn (by positivity) hme hg ((integral_mono_ae hg ha hu).trans ?_)
  rw [integral_const_mul,←integral_prod _ hi,mul_pow,pow_mul (Real.sqrt _),
    Real.sq_sqrt measureReal_nonneg]
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans ?_
  rw [←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hb _)
  by_cases hh : ρ.real univ = 0
  · rw [hh,mul_zero]
    positivity
  rw [div_mul_cancel₀ _ hh]

end Bound
end Critical.Tangent.Even

