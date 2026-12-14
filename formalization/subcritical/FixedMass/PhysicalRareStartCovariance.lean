import FixedMass.PhysicalArityMassModels
import FixedMass.PhysicalArityProfileValidMarks
import FixedMass.PhysicalMarkedMixedClockAtRadius
import FixedMass.PhysicalTerminalCovarianceClock
import FixedMass.CovarianceClockErrorRate

/-! The covariance at the retained lower clock is the covariance of
the actual constant Fourier observation on that prefix. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass ENNReal Topology

noncomputable section
namespace FixedMass

local instance physicalRareStartCovarianceFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem tendsto_rareScreenedStartClock_div_log
    {I : Type*} {l : Filter I} {L T : I → ℝ} {tLim : ℝ}
    (hL : Tendsto L l atTop) (hT : Tendsto (fun i => T i/L i) l (𝓝 tLim)) :
    Tendsto (fun i => (T i-20*Real.log (L i))/L i) l (𝓝 tLim) := by
  have hLog : Tendsto (fun x : ℝ => Real.log x/x) atTop (𝓝 0) := by
    simpa only [one_mul,add_zero,pow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)
  have h := hT.sub ((hLog.comp hL).const_mul 20)
  simpa only [Function.comp_apply,mul_zero,sub_zero,sub_div,mul_div_assoc] using h

theorem tendsto_covarianceClock_mul_of_error
    {I : Type*} {l : Filter I} {L s : I → ℝ} {strength tLim : ℝ} (hStrength : 0 < strength)
    (hCrit : strength < lambdaCritical) (htLim : tLim ≤ 1) (hL : Tendsto L l atTop)
    (hs : Tendsto (fun i => s i/L i) l (𝓝 tLim)) {b : I → ℂ}
    (hError : Tendsto (fun i => L i*‖b i-(covarianceClockReference strength (L i) (s i) : ℂ)‖) l (𝓝 0)) :
    Tendsto (fun i => (L i : ℂ)*b i) l (𝓝 (varianceFlow strength tLim : ℂ)) := by
  let e (i : I) : ℂ := covarianceClockReference strength (L i) (s i)
  have hRef : Tendsto (fun i => (L i : ℂ)*e i) l (𝓝 (varianceFlow strength tLim : ℂ)) := by
    have hC := (hasDerivAt_varianceFlow hStrength hCrit htLim).continuousAt
    refine (Complex.continuous_ofReal.continuousAt.tendsto.comp (hC.tendsto.comp hs)).congr' ?_
    filter_upwards [hL.eventually_gt_atTop 0] with i hi
    have hLi : (L i : ℂ) ≠ 0 := by exact_mod_cast hi.ne'
    dsimp only [Function.comp_apply,e,covarianceClockReference]
    rw [Complex.ofReal_div]
    field_simp [hLi]
  have hErr : Tendsto (fun i => (L i : ℂ)*(b i-e i)) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine hError.congr' ?_
    filter_upwards [hL.eventually_gt_atTop 0] with i hi
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hi.le]
  simpa only [zero_add,mul_sub,sub_add_cancel] using hErr.add hRef

set_option maxHeartbeats 3000000 in
theorem physicalRarePrefix_testedCovariance_eq_clock_mass
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (q : Fin n → ScreeningRadius) (L : ℝ) {m δ ρ r₀ s θ : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hρ : 0 < ρ) (hr₀ : 0 < r₀) (hθ : 0 < θ)
    (hRad : r₀*Real.exp s = ρ) (init : ScreeningPotentialSection Ω) :
    let μ := physicalScreeningProductLaw P L q
    let U := physicalScreeningOnProduct m hm init q
    let Uv := physicalScreeningValidOnProduct hm init q
    (∀ p, physicalScreeningGapAt m hm hρ δ (Uv.operator p)) →
    let V := effectivePotential (cutoffGreen m (ρ^2) hm (pow_pos hρ 2)) ∘ U.operator
    let X p := kernelPair (V p) (torusOperatorFourierBasis 1 0) (torusOperatorFourierBasis 1 0)
    physicalTestedCovariance μ X X = physicalArityFullMass μ hθ (ordinaryEffectivePath hm r₀ U.operator s) 2 := by
  intro μ U Uv hGap V X
  letI : IsProbabilityMeasure μ := physicalScreeningProductLaw_isProbabilityMeasure P L q
  let K := cutoffGreen m (ρ^2) hm (pow_pos hρ 2)
  let Vv := effectivePotential K ∘ Uv.operator
  let Y p := kernelPair (Vv p) (torusOperatorFourierBasis 1 0) (torusOperatorFourierBasis 1 0)
  have hGreen : cutoffGreenLog m hm r₀ s = K := cutoffGreenLog_eq_of_radius hm hr₀ hρ hRad.symm
  have hVv : Vv = ordinaryEffectivePath hm r₀ Uv.operator s := by unfold ordinaryEffectivePath; rw [hGreen] <;> rfl
  let M := Uv.bound+Uv.bound^2*(δ/ρ^2)⁻¹
  have hM : 0 ≤ M := by
    dsimp only [M]
    have := Uv.bound_nonneg
    positivity
  have hV (p) : ‖Vv p‖ ≤ M := by
    have h := (effective_fields_norm_le hm (pow_pos hρ 2) (div_pos hδ (sq_pos_of_pos hρ))
      (Uv.operator p) (Uv.operator_inner_symmetric p) (hGap p)).1
    exact h.trans (add_le_add (Uv.operator_norm_le p) (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (Uv.operator_norm_le p) 2)
      (inv_nonneg.mpr (div_nonneg hδ.le (sq_nonneg _)))))
  have hMeas f : Measurable (fun p ↦ Vv p f) :=
    (Uv.measurable_effectiveAction m (ρ^2) hm (pow_pos hρ 2) f).fst
  have hCov : physicalArityFullMass μ hθ Vv 2 = physicalTestedCovariance μ Y Y :=
    physicalArityFullMass_two_eq_testedCovariance μ hθ hM Vv hMeas hV
  have hAe : X =ᵐ[μ] Y := by
    have h := operator_physicalScreeningOnProduct_valid_ae_eq P L m hm init q
    filter_upwards [h] with p hp
    change Uv.operator p = U.operator p at hp
    change kernelPair (effectivePotential K (U.operator p)) _ _ =
      kernelPair (effectivePotential K (Uv.operator p)) _ _
    rw [hp]
  have hTransfer : physicalTestedCovariance μ X X = physicalTestedCovariance μ Y Y := by
    unfold physicalTestedCovariance
    rw [integral_congr_ae hAe,integral_congr_ae (hAe.mul hAe)]
  refine hTransfer.trans (hCov.symm.trans ?_)
  rw [hVv]
  exact physicalArityFullMass_validEffectivePath (r₀ := r₀) P L q hm hθ init s 2

set_option maxHeartbeats 3000000 in
theorem tendsto_physicalRareScreenedPrefix_covariance_of_clock
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {I : Type*} {l : Filter I} {m δ α strength tLim E Bmass : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hStrength : 0 < strength)
    (hCrit : strength < lambdaCritical) (htLim : tLim ≤ 1) (hE : 0 ≤ E) (hBmass : 0 ≤ Bmass) (p : ℕ)
    (L r₀ ρ R s : I → ℝ) (hr₀ : ∀ i, 0 < r₀ i) (hρ : ∀ i, 0 < ρ i)
    (hL : Tendsto L l atTop) (hR : Tendsto R l (𝓝 0))
    (hClock : Tendsto (fun i => s i/L i) l (𝓝 tLim))
    (N : I → ℕ) (q : ∀ i, Fin (N i) → ScreeningRadius) (init : I → ScreeningPotentialSection Ω) :
    let μ (i : I) := physicalScreeningProductLaw P (L i) (q i)
    let U (i : I) := physicalScreeningOnProduct m hm (init i) (q i)
    let Uv (i : I) := physicalScreeningValidOnProduct hm (init i) (q i)
    let ht (i : I) := mul_pos hα (sq_pos_of_pos (hρ i))
    let V (i : I) := effectivePotential (cutoffGreen m ((ρ i)^2) hm (pow_pos (hρ i) 2)) ∘ (U i).operator
    let X (i : I) p := kernelPair (V i p) (torusOperatorFourierBasis 1 0) (torusOperatorFourierBasis 1 0)
    (∀ᶠ i in l, s i ≤ L i ∧ r₀ i*Real.exp (s i) = ρ i ∧
      ∀ p, physicalScreeningGapAt m hm (hρ i) δ ((Uv i).operator p)) →
    (∀ᶠ i in l,
      ‖physicalArityFullMass (μ i) (ht i) (ordinaryEffectivePath hm (r₀ i) (U i).operator (s i)) 2-
          (covarianceClockReference strength (L i) (s i) : ℂ)‖ ≤
        E*covarianceClockErrorRate strength p (L i) (R i)*Real.exp ((2*rgCoefficient*(Bmass*(strength/Real.sqrt (L i))^2))*s i)) →
    Tendsto (fun i => (L i : ℂ)*physicalTestedCovariance (μ i) (X i) (X i)) l (𝓝 (varianceFlow strength tLim : ℂ)) := by
  intro μ U Uv ht V X hGap hErr
  let D (i : I) := E*covarianceClockErrorRate strength p (L i) (R i)
  let M (i : I) := Bmass*(strength/Real.sqrt (L i))^2
  let e (i : I) : ℂ := physicalTestedCovariance (μ i) (X i) (X i)-(covarianceClockReference strength (L i) (s i):ℂ)
  have hD : Tendsto (fun i => L i*D i) l (𝓝 0) := by
    have h := (tendsto_covarianceClockErrorRate_normalized strength p L R hL hR).const_mul E
    simpa only [D,mul_zero,mul_left_comm] using h
  have hTail : Tendsto (fun i => L i*‖e i‖) l (𝓝 0) := by
    refine tendsto_covarianceClock_error_of_budget (S := s) (M := M) (κ := rgCoefficient) (B := Bmass*strength^2)
      (by unfold rgCoefficient; positivity) hD ?_
    filter_upwards [hL.eventually_ge_atTop (1:ℝ),hGap,hErr] with i hLi ⟨hs,hRad,hGap⟩ hErr
    have hL₀ : 0 < L i := zero_lt_one.trans_le hLi
    have hM : 0 ≤ M i := mul_nonneg hBmass (sq_nonneg _)
    have hD' : 0 ≤ D i := by
      have hLog := Real.log_nonneg hLi
      dsimp only [D,covarianceClockErrorRate]
      positivity
    have hM' : L i*M i = Bmass*strength^2 := by
      dsimp only [M]
      rw [div_pow,Real.sq_sqrt hL₀.le]
      field_simp [hL₀.ne']
      <;> ring
    refine ⟨hL₀.le,hM,hD',hs,hM'.le,?_⟩
    have hEq : physicalTestedCovariance (μ i) (X i) (X i) =
        physicalArityFullMass (μ i) (ht i) (ordinaryEffectivePath hm (r₀ i) (U i).operator (s i)) 2 :=
      physicalRarePrefix_testedCovariance_eq_clock_mass (q i) (L i) hm hδ (hρ i) (hr₀ i) (ht i) hRad (init i) hGap
    dsimp only [e]
    rw [hEq]
    exact hErr
  exact tendsto_covarianceClock_mul_of_error hStrength hCrit htLim hL hClock hTail

end FixedMass
