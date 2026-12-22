import Critical.FastFluxProjection

noncomputable section
namespace Critical.LinearFlow.Meter
open MeasureTheory Filter Shield.Alarm.Mass
set_option maxHeartbeats 260000

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {f g : Ω → ℝ} {S : Set Ω} {A B N σ H : ℝ}

theorem scalar_fade [IsFiniteMeasure μ] (hi : Integrable f μ)
    (hs : MeasurableSet S) (hf : ∀ᵐ z ∂μ, |f z| ≤ A) :
    |(∫ z, f z ∂μ) - ∫ z in S, f z ∂μ| ≤ μ.real Sᶜ*A := by
  rw [← integral_add_compl hs hi,add_sub_cancel_left,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (integrable_const A) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_of_ae hf] with z hz
    rwa [Real.norm_eq_abs]
  rw [setIntegral_const,smul_eq_mul]

theorem drift_fade [IsProbabilityMeasure μ] (hi : Integrable f μ) (hj : Integrable g μ)
    (hs : MeasurableSet S) (ha : 0 ≤ A) (hf : ∀ z, |f z| ≤ A) (hg : ∀ᵐ z ∂μ, |g z| ≤ B) :
    |Moment.drift μ f g - 2*cov μ f (S.indicator g)| ≤ 4*A*(μ.real Sᶜ*B) := by
  have he : |∫ z, f z ∂μ| ≤ A := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (integrable_const A) ?_).trans_eq ?_
    · exact .of_forall fun z => by rw [Real.norm_eq_abs]; exact hf z
    simp
  have hc : Integrable (fun z => f z*g z) μ := by
    refine (hj.norm.const_mul A).mono' (hi.aestronglyMeasurable.mul hj.aestronglyMeasurable)
      (.of_forall fun z => ?_)
    rw [norm_mul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hf z) (norm_nonneg _)
  have hh : ∀ᵐ z ∂μ, |f z*g z| ≤ A*B := by
    filter_upwards [hg] with z hz
    rw [abs_mul]
    exact mul_le_mul (hf z) hz (abs_nonneg _) ha
  have h₁ := scalar_fade hc hs hh
  have h₂ := mul_le_mul he (scalar_fade hj hs hg) (abs_nonneg _) ha
  rw [← abs_mul] at h₂
  have hx : (fun z => f z*S.indicator g z) = S.indicator (fun z => f z*g z) := by
    funext z
    by_cases hz : z ∈ S <;> simp [hz]
  rw [Moment.drift,integral_const_mul,cov,hx,integral_indicator hs,integral_indicator hs]
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp h₁,abs_le.mp h₂]

theorem drift_fade_fee {δ : ℝ} (hd : δ < 1/200)
    (hn : 1 ≤ N) (hm : N ≤ H) (hh : 256 ≤ H)
    (hσ : 0 ≤ σ) (hA : 0 ≤ A) (ha : A*H^32 ≤ 1) :
    N*(4*H^6*(A*(σ*H^18))) ≤ N^(-(2*δ))*σ/4 := by
  have hp := zero_lt_one.trans_le hn
  have hpos := hp.trans_le hm
  have hu : N⁻¹ ≤ N^(-(2*δ)) := by
    have h₀ : (-1:ℝ) ≤ -(2*δ) := by linarith only [hd]
    have he := Real.rpow_le_rpow_of_exponent_le hn h₀
    rwa [Real.rpow_neg hp.le,Real.rpow_one] at he
  have h₀ : 16*N^2 ≤ H^8 := by
    rw [show (8:ℕ) = 6+2 from rfl,pow_add]
    exact mul_le_mul (le_trans (by linarith only [hh] : (16:ℝ) ≤ H)
      (le_self_pow₀ (hn.trans hm) (by decide))) (pow_le_pow_left₀ hp.le hm 2)
      (sq_nonneg _) (by positivity)
  have he : 16*N*(A*H^24) ≤ N⁻¹ := by
    rw [← one_div,le_div_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_right h₀ (show 0 ≤ A*H^24 by positivity),ha]
  linarith only [mul_le_mul_of_nonneg_right (he.trans hu) hσ]

end Critical.LinearFlow.Meter
