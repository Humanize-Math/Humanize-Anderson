import Critical.TransitArcScalarFace
import Critical.FastFluxProjection

noncomputable section
namespace Critical.Tangent.Cubic.Feed.Scalar
open PAM4D FixedMass MeasureTheory Filter Shield.Alarm.Mass
open scoped ENNReal
set_option maxHeartbeats 320000

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {V : Channels Ω} {f g : Ω → ℝ} {Y : Ω → ℂ} {A σ : ℝ}

theorem base_real (hf : ∀ z, (V 0 0).value z = (f z:ℂ)) :
    base μ V = cov μ f f := by
  have he : (V 0 0).value * (V 0 0).value = fun z => ((f z*f z:ℝ):ℂ) := by
    funext z
    rw [Pi.mul_apply,hf,Complex.ofReal_mul]
  rw [base,plain,pair,he,avg,avg,show (V 0 0).value = fun z => (f z:ℂ) from funext hf,
    integral_complex_ofReal,integral_complex_ofReal,← Complex.ofReal_mul,← Complex.ofReal_sub,
    Complex.ofReal_re]
  rfl

theorem pair_real (hi : Integrable f μ) (ha : ∀ z, |f z| ≤ A) (hy : Integrable Y μ)
    (hg : ∀ᵐ z ∂μ, (Y z).re = g z) :
    (pair μ (fun z => (f z:ℂ)) Y).re = cov μ f g := by
  have hx : Integrable ((fun z => (f z:ℂ))*Y) μ := by
    refine (hy.norm.const_mul A).mono' (hi.ofReal.aestronglyMeasurable.mul
      hy.aestronglyMeasurable) (.of_forall fun z => ?_)
    rw [Pi.mul_apply,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (ha z) (norm_nonneg _)
  have hr {X : Ω → ℂ} (h : Integrable X μ) :
      (∫ z, (X z).re ∂μ) = (∫ z, X z ∂μ).re := integral_re h
  rw [pair,avg,avg,avg,Complex.sub_re,integral_complex_ofReal,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    ← hr hx,← hr hy,cov]
  congr 1
  · refine integral_congr_ae (hg.mono fun z hz => ?_)
    change ((f z:ℂ)*Y z).re = f z*g z
    rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,hz]
  rw [integral_congr_ae hg]

theorem mark_real (hf : ∀ z, (V 0 0).value z = (f z:ℂ))
    (hi : Integrable f μ) (ha : ∀ z, |f z| ≤ A) (hy : Integrable (V 0 0).tangent μ)
    (hg : ∀ᵐ z ∂μ, ((V 0 0).tangent z).re = g z) (σ : ℝ) :
    mark μ V σ = 2*cov μ f g/σ := by
  rw [mark,marked,d2,pair_swap μ (V 0 0).tangent,Complex.add_re,
    show (V 0 0).value = fun z => (f z:ℂ) from funext hf,pair_real hi ha hy hg,two_mul]

end Critical.Tangent.Cubic.Feed.Scalar
