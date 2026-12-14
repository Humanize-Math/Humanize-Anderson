import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Analysis.Normed.Module.Basic

/-!
# Second moments of weighted Fourier and kernel integrals
-/

open Function MeasureTheory
open scoped ENNReal

noncomputable section
namespace PAM4D

variable {Ω F E : Type*} [MeasurableSpace Ω] [MeasurableSpace F]
variable [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {μ : Measure Ω} {ν : Measure F} [SFinite μ] [SFinite ν]

/-- Integrating a weighted random kernel costs the square of the
absolute mass of the weight in a second-moment estimate. -/
theorem weightedIntegral_lintegral_norm_sq_le (a : F → ℂ) (ha : Measurable a)
    (G : Ω × F → E) [MeasurableSpace E] [BorelSpace E] (hG : Measurable G)
    {B : ℝ≥0∞} (hB : ∀ t, (∫⁻ ω, ENNReal.ofReal (‖G (ω,t)‖ ^ 2) ∂μ) ≤ B) :
    (∫⁻ ω, ENNReal.ofReal (‖∫ t, a t • G (ω,t) ∂ν‖ ^ 2) ∂μ) ≤
      (∫⁻ t, ENNReal.ofReal ‖a t‖ ∂ν) ^ 2 * B := by
  let w (t : F) := ENNReal.ofReal ‖a t‖
  have hw : Measurable w := ha.norm.ennreal_ofReal
  let C := ∫⁻ t, w t ∂ν
  let ρ := ν.withDensity w
  have hρ : ρ Set.univ = C := by
    dsimp only [ρ, C]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hSquare (ω : Ω) : ENNReal.ofReal (‖∫ t, a t • G (ω,t) ∂ν‖ ^ 2) ≤
      C * ∫⁻ t, w t * ENNReal.ofReal (‖G (ω,t)‖ ^ 2) ∂ν := by
    let b (t : F) := ENNReal.ofReal ‖G (ω,t)‖
    have hb : Measurable b := (hG.comp (measurable_const.prodMk measurable_id)).norm.ennreal_ofReal
    have h₁ : ENNReal.ofReal ‖∫ t, a t • G (ω,t) ∂ν‖ ≤ ∫⁻ t, b t ∂ρ := by
      dsimp only [ρ]
      rw [ofReal_norm_eq_enorm, lintegral_withDensity_eq_lintegral_mul _ hw hb]
      refine (enorm_integral_le_lintegral_enorm _).trans_eq ?_
      apply lintegral_congr
      intro t
      rw [← ofReal_norm_eq_enorm, norm_smul, ENNReal.ofReal_mul (norm_nonneg _)]
      rfl
    have hCauchy := ENNReal.lintegral_mul_le_Lp_mul_Lq ρ Real.HolderConjugate.two_two
      (f := (1 : F → ℝ≥0∞)) (g := b) measurable_const.aemeasurable hb.aemeasurable
    simp only [one_mul, Pi.one_apply, ENNReal.one_rpow, lintegral_const, hρ] at hCauchy
    have hCauchySq := pow_le_pow_left' hCauchy 2
    have hPower (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = x := by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    rw [mul_pow, hPower, hPower] at hCauchySq
    rw [ENNReal.ofReal_pow (norm_nonneg _)]
    refine (pow_le_pow_left' h₁ 2).trans (hCauchySq.trans_eq ?_)
    congr 1
    dsimp only [ρ]
    rw [lintegral_withDensity_eq_lintegral_mul _ hw (hb.pow_const (2 : ℝ))]
    apply lintegral_congr
    intro t
    change w t * (ENNReal.ofReal ‖G (ω,t)‖) ^ (2 : ℝ) =
      w t * ENNReal.ofReal (‖G (ω,t)‖ ^ 2)
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
      ← ENNReal.ofReal_pow (norm_nonneg _)]
  refine (lintegral_mono hSquare).trans ?_
  let K (ω : Ω) (t : F) := w t * ENNReal.ofReal (‖G (ω,t)‖ ^ 2)
  have hK : Measurable (uncurry K) :=
    (hw.comp measurable_snd).mul (hG.norm.pow_const 2).ennreal_ofReal
  have hKm : Measurable (fun ω ↦ ∫⁻ t, K ω t ∂ν) := hK.lintegral_prod_right'
  change (∫⁻ ω, C * (∫⁻ t, K ω t ∂ν) ∂μ) ≤ C ^ 2 * B
  rw [lintegral_const_mul _ hKm, lintegral_lintegral_swap hK.aemeasurable]
  have hOuter : (∫⁻ t, ∫⁻ ω, K ω t ∂μ ∂ν) ≤ C * B := by
    calc
      _ ≤ ∫⁻ t, w t * B ∂ν := by
        apply lintegral_mono
        intro t
        have hω : Measurable (fun ω : Ω ↦ ‖G (ω,t)‖ ^ 2) :=
          (hG.comp (measurable_id.prodMk measurable_const)).norm.pow_const 2
        change (∫⁻ ω, w t * ENNReal.ofReal (‖G (ω,t)‖ ^ 2) ∂μ) ≤ w t * B
        rw [lintegral_const_mul _ hω.ennreal_ofReal]
        exact mul_le_mul_left' (hB t) _
      _ = _ := lintegral_mul_const B hw
  simpa only [pow_two, mul_assoc] using mul_le_mul_left' hOuter C

end PAM4D
