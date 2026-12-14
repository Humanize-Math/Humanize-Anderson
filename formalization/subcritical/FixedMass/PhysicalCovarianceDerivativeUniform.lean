import FixedMass.PhysicalOrdinaryMassRiccatiInterval
import FixedMass.PhysicalThirdDefectValidCrude
import FixedMass.PhysicalValidMassDerivative

/-! The covariance derivative only needs the rough third arity for its
order-four bound. The bound also applies to the actual frozen source. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass Classical ENNReal

noncomputable section
namespace FixedMass

local instance physicalCovarianceDerivativeUniformUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2400000 in
theorem exists_physicalCovarianceDerivative_uniform_le {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1 / 4) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
        {m r₀ ε B δ t : ℝ} (hm : 0 < m) (hr₀ : 0 < r₀) (hε : 0 < ε) (hB : 0 ≤ B)
        (hδ : 0 < δ) (ht : 0 < t) (strength counterterm L : ℝ) {n : ℕ} (Q : Fin n → ScreeningRadius)
        {u v : ℝ},
      let μ := physicalScreeningProductLaw P L Q
      let U₀ := clampedScreeningInitial hB strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let U := physicalScreeningValidOnProduct hm U₀ Q
      let raw := physicalScreeningOnProduct m hm U₀ Q
      let r (s : ℝ) := Real.exp s*r₀
      let V := ordinaryEffectivePath hm r₀ U.operator
      let rawV := ordinaryEffectivePath hm r₀ raw.operator
      let a (s : ℝ) := ((r s)^2 : ℝ)*physicalArityFullMass μ ht (rawV s) 1
      let b (s : ℝ) := physicalArityFullMass μ ht (rawV s) 2
      let ht₀ (s : ℝ) := mul_pos hα (cutoffTime_pos hr₀ s)
      let W₃ (s : ℝ) := ordinaryCumulantNorm 3 (r s) (physicalThirdDefectAtHeat μ (r₀ := r₀)
        hm (ht₀ s) raw.operator s)
      let h (s : ℝ) := a s+(heatContractionConstant : ℝ)*b s
      (r v)^2 ≤ 1/2 →
      (r v)^2 ≤ (1+δ/2)*(r u)^2 →
      (∀ ω, physicalScreeningGapAt m hm (mul_pos (Real.exp_pos u) hr₀) (3*δ) (U.operator ω)) →
      ∀ s ∈ Icc u v, ∀ A B₀ Q₃ : ℝ, 0 ≤ A → 0 ≤ B₀ → 0 ≤ Q₃ →
        ‖a s‖ ≤ A → ‖b s‖ ≤ B₀ → physicalArityProfile μ (ht₀ s) (V s) (r s) 8 3 ≤ ENNReal.ofReal Q₃ →
        ‖deriv b s‖ ≤ C*(Q₃+A*B₀+(1+m)*B₀^2) ∧
        ‖∫ x : Fin 2 × Bool → UnitTorus,physicalFrozenCumulantGenerator μ hm hr₀ ht U.operator x s‖ ≤
          C*(Q₃+A*B₀+(1+m)*B₀^2) := by
  obtain ⟨C₀,K,H,Kb,hC₀,hK,hH,hKb,hFlow⟩ := exists_physicalOrdinaryMassRiccatiInterval_le hα hα'
  obtain ⟨G,hG,hCrude⟩ := exists_physicalThirdDefect_validInterval_crudeNorm_le hα
  let I₀ := heatContractionConstant
  have hI₀ : 0 ≤ I₀ := heatContractionConstant_pos.le
  have hκ : 0 ≤ rgCoefficient := by
    rw [rgCoefficient_eq_heatContraction]
    positivity
  let C := H+8+H*G+8*I₀+Kb+rgCoefficient
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C,hC,?_⟩
  intro Ω _ P _ φ W m r₀ ε B δ t hm hr₀ hε hB hδ ht strength counterterm L n Q u v
    μ U₀ U raw r V rawV a b ht₀ W₃ h hHalf hRatio hPost s hs A B₀ Q₃ hA hB₀ hQ₃ hAs hBs hArity
  have hValid := @hFlow Ω _ P _ φ W m r₀ ε B δ t hm hr₀ hε hB hδ ht
    strength counterterm L n Q u v hHalf hRatio hPost
  have hDb := (hValid.2.2 s hs).2.2.2
  change ‖deriv b s-(rgCoefficient : ℂ)*(b s)^2‖ ≤
    H*W₃ s+8*‖h s‖*‖b s‖+Kb*(1+m)*(r s)^2*‖b s‖^2 at hDb
  have hW : W₃ s ≤ Q₃+G*‖b s‖^2 := @hCrude Ω _ P _ φ W m r₀ ε B δ t hm hr₀ hε hB hδ ht
    strength counterterm L n Q u v hRatio hPost s hs Q₃ hQ₃ hArity
  have hbSq : ‖b s‖^2 ≤ B₀^2 := pow_le_pow_left₀ (norm_nonneg _) hBs _
  have hHsum : ‖h s‖ ≤ A+I₀*B₀ := by
    refine (norm_add_le _ _).trans (add_le_add hAs ?_)
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hI₀]
    exact mul_le_mul_of_nonneg_left hBs hI₀
  have hr (s : ℝ) : 0 < r s := mul_pos (Real.exp_pos _) hr₀
  have hrM : Monotone r := fun _ _ hab ↦ mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hab) hr₀.le
  have hrS : (r s)^2 ≤ 1 := (pow_le_pow_left₀ (hr s).le (hrM hs.2) 2).trans (hHalf.trans (by norm_num))
  have hR : Kb*(1+m)*(r s)^2*‖b s‖^2 ≤ Kb*(1+m)*B₀^2 := by
    have hPos : 0 ≤ Kb*(1+m) := by positivity
    have hh := mul_le_mul (mul_le_mul_of_nonneg_left hrS hPos) hbSq (sq_nonneg _)
      (mul_nonneg hPos (by norm_num : (0:ℝ) ≤ 1))
    simpa only [mul_one] using hh
  have hM : 8*‖h s‖*‖b s‖ ≤ 8*(A+I₀*B₀)*B₀ :=
    mul_le_mul (mul_le_mul_of_nonneg_left hHsum (by norm_num)) hBs (norm_nonneg _) (by positivity)
  have hDeriv : ‖deriv b s‖ ≤ C*(Q₃+A*B₀+(1+m)*B₀^2) := by
    let x := (rgCoefficient : ℂ)*(b s)^2
    have hx : ‖x‖ = rgCoefficient*‖b s‖^2 := by
      dsimp only [x]
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hκ,norm_pow]
    calc
      ‖deriv b s‖ = ‖(deriv b s-x)+x‖ := by rw [sub_add_cancel]
      _ ≤ ‖deriv b s-x‖+‖x‖ := norm_add_le _ _
      _ ≤ H*(Q₃+G*B₀^2)+8*(A+I₀*B₀)*B₀+Kb*(1+m)*B₀^2+rgCoefficient*B₀^2 := by
        rw [hx]
        exact add_le_add (hDb.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left
          (hW.trans (add_le_add_left (mul_le_mul_of_nonneg_left hbSq hG) _)) hH) hM) hR))
          (mul_le_mul_of_nonneg_left hbSq hκ)
      _ ≤ _ := by
        have hHG := mul_nonneg hH hG
        have hI₀' : 0 ≤ 8*I₀ := mul_nonneg (by norm_num) hI₀
        have h1 : H ≤ C := by dsimp only [C]; linarith only [hHG,hI₀',hKb,hκ]
        have h2 : (8:ℝ) ≤ C := by dsimp only [C]; linarith only [hHG,hI₀',hKb,hκ,hH]
        have h3 : H*G+8*I₀+Kb+rgCoefficient ≤ C := by dsimp only [C]; linarith
        have hBTerm : B₀^2 ≤ (1+m)*B₀^2 := le_mul_of_one_le_left (sq_nonneg _) (by linarith only [hm])
        have hCoeff : 0 ≤ H*G+8*I₀+rgCoefficient := by positivity
        have h3' := mul_le_mul_of_nonneg_right h3 (mul_nonneg (by positivity : 0 ≤ 1+m) (sq_nonneg B₀))
        nlinarith only [mul_le_mul_of_nonneg_right h1 hQ₃,mul_le_mul_of_nonneg_right h2 (mul_nonneg hA hB₀),
          h3',mul_le_mul_of_nonneg_left hBTerm hCoeff]
  have hGen := physicalArityFullMass_hasDerivAt_frozen_of_validInterval (P := P)
    hm hr₀ hδ ht U₀ L Q 2 hRatio hPost s hs
  change HasDerivAt b _ s at hGen
  exact ⟨hDeriv,hGen.deriv ▸ hDeriv⟩

end FixedMass
