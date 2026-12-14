import Mathlib.Analysis.Fourier.Inversion

/-! Uniqueness of the causal Bochner Laplace transform at continuity
points. This applies to vector or operator valued semigroups. -/

open Filter Function MeasureTheory Set VectorFourier
open scoped BigOperators ENNReal FourierTransform Topology

noncomputable section

namespace PAM4D

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
private theorem integrable_unit_phase {ν : Measure ℝ} {F : ℝ → E} (hF : Integrable F ν)
    {phase : ℝ → ℂ} (hPhase : StronglyMeasurable phase) (hOne : ∀ s, ‖phase s‖ = 1) :
    Integrable (fun s => phase s • F s) ν := by
  have hSm := hPhase.aestronglyMeasurable.smul hF.aestronglyMeasurable
  exact Integrable.mono (f := fun s => phase s • F s) hF hSm
    (.of_forall fun s => by rw [norm_smul, hOne, one_mul])

set_option maxHeartbeats 500000 in
theorem causalBochnerLaplace_eq_at_of_eq_line (F G : ℝ → E) (a : ℝ)
    (hFI : IntegrableOn (fun s : ℝ => Complex.exp (-(a : ℂ) * (s : ℂ)) • F s) (Ioi 0))
    (hGI : IntegrableOn (fun s : ℝ => Complex.exp (-(a : ℂ) * (s : ℂ)) • G s) (Ioi 0))
    (hLap : ∀ τ : ℝ,
      (∫ s : ℝ in Ioi 0, Complex.exp (-((a : ℂ) + τ * Complex.I) * (s : ℂ)) • F s) =
        ∫ s : ℝ in Ioi 0, Complex.exp (-((a : ℂ) + τ * Complex.I) * (s : ℂ)) • G s)
    {t : ℝ} (ht : 0 < t) (hFc : ContinuousAt F t) (hGc : ContinuousAt G t) :
    F t = G t := by
  let w (s : ℝ) := Complex.exp (-(a : ℂ) * (s : ℂ))
  let Z (s : ℝ) := w s • (F s - G s)
  let W := (Ioi (0 : ℝ)).indicator Z
  have hZI : IntegrableOn Z (Ioi 0) := by
    simpa only [Z, w, smul_sub] using hFI.sub hGI
  have hWI : Integrable W := (integrable_indicator_iff measurableSet_Ioi).mpr hZI
  have hWC : ContinuousAt W t := by
    have hC : ContinuousAt Z t := ((Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).continuousAt).smul (hFc.sub hGc)
    refine hC.congr ?_
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact (indicator_of_mem hs Z).symm
  have hFour : 𝓕 W = 0 := by
    ext k
    rw [Real.fourierIntegral_real_eq_integral_exp_smul]
    let b := 2 * Real.pi * k
    let c (s : ℝ) := Complex.exp (-((a : ℂ) + b * Complex.I) * (s : ℂ))
    have hEq : (fun s : ℝ => Complex.exp (((-2 * Real.pi * s * k : ℝ) : ℂ) * Complex.I) • W s) =
        (Ioi (0 : ℝ)).indicator (fun s => c s • (F s - G s)) := by
      funext s
      change _ • (Ioi (0 : ℝ)).indicator Z s = _
      by_cases hs : s ∈ Ioi (0 : ℝ)
      · rw [indicator_of_mem hs, indicator_of_mem hs]
        simp only [Z, w, c, smul_smul, ← Complex.exp_add]
        congr 2
        push_cast
        dsimp [b]
        push_cast
        ring
      · rw [indicator_of_not_mem hs, indicator_of_not_mem hs, smul_zero]
    rw [hEq, integral_indicator measurableSet_Ioi]
    let phase (s : ℝ) := Complex.exp (((-(b*s) : ℝ) : ℂ) * Complex.I)
    have hPhase : StronglyMeasurable phase := (by dsimp [phase]; fun_prop : Continuous phase).stronglyMeasurable
    have hWeight (J : ℝ → E) (hI : IntegrableOn (fun s : ℝ => w s • J s) (Ioi 0)) :
        IntegrableOn (fun s : ℝ => c s • J s) (Ioi 0) := by
      have e (s : ℝ) : c s • J s = phase s • (w s • J s) := by
        have hScalar : c s = phase s * w s := by
          simp only [c, w, phase, ← Complex.exp_add]
          apply congrArg Complex.exp
          push_cast
          ring
        rw [hScalar, mul_smul]
      have hOne (s : ℝ) : ‖phase s‖ = 1 := by simp [phase, Complex.norm_exp, Complex.mul_re]
      have h := integrable_unit_phase hI hPhase hOne
      rw [funext e]
      exact h
    simp only [smul_sub]
    rw [integral_sub (hWeight F hFI) (hWeight G hGI)]
    change (∫ s : ℝ in Ioi 0, Complex.exp (-((a : ℂ) + b * Complex.I) * (s : ℂ)) • F s) -
        (∫ s : ℝ in Ioi 0, Complex.exp (-((a : ℂ) + b * Complex.I) * (s : ℂ)) • G s) = _
    rw [hLap b, sub_self]
    rfl
  have hHat : Integrable (𝓕 W) := hFour.symm ▸ integrable_zero ℝ E volume
  have hp := hWI.fourier_inversion hHat hWC
  have hw : W t = 0 := by
    rw [← hp, hFour, Real.fourierIntegralInv_eq_fourierIntegral_neg,
      Real.fourierIntegral_real_eq_integral_exp_smul]
    simp
  have hZero : w t • (F t - G t) = 0 := by
    have htI : t ∈ Ioi (0 : ℝ) := ht
    simpa only [W, indicator_of_mem htI, Z] using hw
  exact sub_eq_zero.mp ((smul_eq_zero.mp hZero).resolve_left (Complex.exp_ne_zero _))

end PAM4D
