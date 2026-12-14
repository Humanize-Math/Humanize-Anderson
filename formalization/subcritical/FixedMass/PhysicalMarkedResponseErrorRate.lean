import FixedMass.CoreStripPhysicalRates
import FixedMass.PhysicalMarkedTerminalReference
import FixedMass.CovarianceClockErrorRate

/-! The three marked response errors in §4.4 vanish on the physical
terminal clock. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass Topology

noncomputable section
namespace FixedMass

def markedResponseErrorRate (strength : ℝ) (p : ℕ) (L r : ℝ) : ℝ :=
  let g := strength*L^(-1/2:ℝ)
  (1+Real.log L)^p*(L*g^3+g^2)+L*g^2*r^2+L^(-2:ℝ)

theorem covarianceClockErrorRate_normalized_le_markedResponseErrorRate
    {strength L r : ℝ} (hStrength : 0 ≤ strength) (hL : 1 ≤ L) (p : ℕ) :
    L*covarianceClockErrorRate strength p L r ≤
      (1+strength^2)*markedResponseErrorRate strength p L r := by
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  let g := strength*L^(-1/2:ℝ)
  let W := (1+Real.log L)^p
  have hg : 0 ≤ g := by dsimp only [g]; positivity
  have hW : 0 ≤ W := by
    dsimp only [W]
    have := Real.log_nonneg hL
    positivity
  have hg₂ : L*g^2 = strength^2 := by
    dsimp only [g]
    rw [mul_pow,← Real.rpow_mul_natCast hL₀.le]
    have h : (-1/2:ℝ)*(2:ℕ) = -1 := by norm_num
    rw [h,Real.rpow_neg_one]
    field_simp
  have hg₄ : L*g^4 = strength^2*g^2 := by
    calc
      _ = (L*g^2)*g^2 := by ring
      _ = _ := by rw [hg₂]
  have hg₅ : L*(L*g^5) = strength^2*(L*g^3) := by
    calc
      _ = (L*g^2)*(L*g^3) := by ring
      _ = _ := by rw [hg₂]
  have hRadial : L*(L*g^4*r^2) = strength^2*(L*g^2*r^2) := by
    rw [hg₄]
    ring
  have hTail : L*L^(-3:ℝ) = L^(-2:ℝ) := by
    nth_rw 1 [← Real.rpow_one L]
    rw [← Real.rpow_add hL₀]
    congr 1
    norm_num
  change L*(W*(L*g^5+g^4+g^3)+L*g^4*r^2+L^(-3:ℝ)) ≤
    (1+strength^2)*(W*(L*g^3+g^2)+L*g^2*r^2+L^(-2:ℝ))
  calc
    _ = W*(L*(L*g^5)+L*g^4+L*g^3)+L*(L*g^4*r^2)+L*L^(-3:ℝ) := by ring
    _ = W*(strength^2*(L*g^3)+strength^2*g^2+L*g^3)+strength^2*(L*g^2*r^2)+L^(-2:ℝ) := by
      rw [hRadial,hg₄,hg₅,hTail]
    _ ≤ _ := by
      have h₀ : 0 ≤ W*g^2 := by positivity
      have h₁ : 0 ≤ L*g^2*r^2 := by positivity
      have h₂ : 0 ≤ strength^2*L^(-2:ℝ) := by positivity
      linear_combination h₀+h₁+h₂

set_option maxHeartbeats 1300000 in
theorem tendsto_markedResponseErrorRate {I : Type*} {l : Filter I}
    (strength : ℝ) (p : ℕ) (L r : I → ℝ) (hL : Tendsto L l atTop) (hr : Tendsto r l (𝓝 0)) :
    Tendsto (fun i => markedResponseErrorRate strength p (L i) (r i)) l (𝓝 0) := by
  let w (a : ℝ) (i : I) := (1+Real.log (L i))^p*(L i)^(-a)
  have hW (a : ℝ) (ha : 1/4 ≤ a) : Tendsto (w a) l (𝓝 0) :=
    (tendsto_coarse_logPower_mul_rpow p ha).comp hL
  have h₁ := (hW (1/2) (by norm_num)).const_mul (strength^3)
  have h₂ := (hW 1 (by norm_num)).const_mul (strength^2)
  have h₃ := (hr.pow 2).const_mul (strength^2)
  have h₄ := (tendsto_rpow_neg_atTop (show (0:ℝ) < 2 by norm_num)).comp hL
  have h := h₁.add (h₂.add (h₃.add h₄))
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero] at h
  refine h.congr' ?_
  filter_upwards [hL.eventually_gt_atTop (0:ℝ)] with i hi
  let x := L i
  let g := strength*x^(-1/2:ℝ)
  have hg (k : ℕ) : g^k = strength^k*x^((-1/2:ℝ)*k) := by
    dsimp only [g]
    rw [mul_pow,← Real.rpow_mul_natCast hi.le]
  have ha : x*g^3 = strength^3*x^(-(1/2):ℝ) := by
    rw [hg]
    have h : x*x^((-1/2:ℝ)*(3:ℕ)) = x^(-(1/2):ℝ) := by
      nth_rw 1 [← Real.rpow_one x]
      rw [← Real.rpow_add hi]
      congr 1
      norm_num
    rw [← h]
    ring
  have hb : g^2 = strength^2*x^(-1:ℝ) := by
    rw [hg]
    norm_num
  have hc : x*g^2 = strength^2 := by
    rw [hb,Real.rpow_neg_one]
    field_simp
  change strength^3*w (1/2) i+(strength^2*w 1 i+(strength^2*(r i)^2+x^(-2:ℝ))) =
    markedResponseErrorRate strength p x (r i)
  change _ = (1+Real.log x)^p*(x*g^3+g^2)+x*g^2*(r i)^2+x^(-2:ℝ)
  rw [ha,hc,hb]
  dsimp only [w,x]
  ring

theorem tendsto_markedResponse_reference_error_of_rate {I : Type*} {l : Filter I}
    (strength : ℝ) (p : ℕ) (L r : I → ℝ) (hL : Tendsto L l atTop) (hr : Tendsto r l (𝓝 0))
    (C : ℝ) (j rref : I → ℂ)
    (hBound : ∀ᶠ i in l, ‖j i-rref i‖ ≤ C*markedResponseErrorRate strength p (L i) (r i)) :
    Tendsto (fun i => j i-rref i) l (𝓝 0) := by
  have hRate := (tendsto_markedResponseErrorRate strength p L r hL hr).const_mul C
  rw [mul_zero] at hRate
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (.of_forall fun _ => norm_nonneg _) hBound hRate)

theorem markedResponseErrorBudget_le {strength L R T κ A : ℝ} (hStrength : 0 ≤ strength)
    (hL : 1 ≤ L) (hT : 0 ≤ T) (hTL : T ≤ L) (hκ : 0 < κ) (hA : 0 ≤ A) (p : ℕ)
    {initial P₀ P₁ P₂ jumps D J : ℝ} (hD : 0 ≤ D) (hJ : 0 ≤ J) :
    let g := strength*L^(-1/2:ℝ)
    let W := (1+Real.log L)^p
    initial ≤ A*W*g^2 →
    P₀ ≤ A*(W*g^3+g^2*R^2+L^(-3:ℝ)) →
    P₁+P₂ ≤ A*W*g^2 → jumps ≤ A*L^(-2:ℝ) →
    D ≤ A*covarianceClockErrorRate strength p L R → J ≤ A →
    κ^(-(1/4:ℝ))*(initial+(P₀*T+P₁+P₂)+jumps+2*heatContractionConstant*D*J*T) ≤
      (κ^(-(1/4:ℝ))*(2*A+2*heatContractionConstant*A^2*(1+strength^2)))*
        markedResponseErrorRate strength p L R := by
  intro g W hInit h₀ h₁ hJump hDb hJb
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hg : 0 ≤ g := by dsimp only [g]; positivity
  have hW : 0 ≤ W := by
    dsimp only [W]
    have := Real.log_nonneg hL
    positivity
  have hI := heatContractionConstant_pos.le
  have hTail : L*L^(-3:ℝ) = L^(-2:ℝ) := by
    nth_rw 1 [← Real.rpow_one L]
    rw [← Real.rpow_add hL₀]
    congr 1
    norm_num
  have hP₀ : P₀*T ≤ A*(W*(L*g^3)+L*g^2*R^2+L^(-2:ℝ)) := by
    have h := (mul_le_mul_of_nonneg_right h₀ hT).trans (mul_le_mul_of_nonneg_left hTL (by positivity))
    calc
      _ ≤ A*(W*g^3+g^2*R^2+L^(-3:ℝ))*L := h
      _ = A*(W*(L*g^3)+L*g^2*R^2+L*L^(-3:ℝ)) := by ring
      _ = _ := by rw [hTail]
  have hCov : 2*heatContractionConstant*D*J*T ≤
      2*heatContractionConstant*A^2*(1+strength^2)*markedResponseErrorRate strength p L R := by
    have hD' : D*T ≤ A*(L*covarianceClockErrorRate strength p L R) := by
      calc
        _ ≤ D*L := mul_le_mul_of_nonneg_left hTL hD
        _ ≤ (A*covarianceClockErrorRate strength p L R)*L := mul_le_mul_of_nonneg_right hDb hL₀.le
        _ = _ := by ring
    have hDJ := mul_le_mul (hD'.trans (mul_le_mul_of_nonneg_left
      (covarianceClockErrorRate_normalized_le_markedResponseErrorRate hStrength hL p) hA)) hJb hJ
      (by dsimp only [markedResponseErrorRate]; positivity)
    calc
      _ = (2*heatContractionConstant)*((D*T)*J) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hDJ (by positivity)).trans_eq (by ring)
  rw [mul_assoc (κ^(-(1/4:ℝ))) (2*A+2*heatContractionConstant*A^2*(1+strength^2))]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hκ.le _)
  change initial+(P₀*T+P₁+P₂)+jumps+2*heatContractionConstant*D*J*T ≤
    (2*A+2*heatContractionConstant*A^2*(1+strength^2))*(W*(L*g^3+g^2)+L*g^2*R^2+L^(-2:ℝ))
  change 2*heatContractionConstant*D*J*T ≤ 2*heatContractionConstant*A^2*(1+strength^2)*
    (W*(L*g^3+g^2)+L*g^2*R^2+L^(-2:ℝ)) at hCov
  have hExtra : 0 ≤ A*(W*(L*g^3)+L*g^2*R^2) := by positivity
  linarith only [hInit,hP₀,h₁,hJump,hCov,hExtra]

theorem tendsto_physicalTerminalConstantMarked_of_rate
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m δ B strength c : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hB : 0 ≤ B)
    (hc : 0 < c) (hStrength : 0 < strength) (hCrit : strength < lambdaCritical)
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (n : ℝ → ℕ) (q : ∀ ε, Fin (n ε) → ScreeningRadius) (counterterm : ℝ → ℝ)
    (C : ℝ) (p : ℕ) :
    let R := terminalPhysicalRadius
    let A (ε : ℝ) := physicalScreeningOnProduct m hm
      (clampedScreeningInitial hB strength ε (counterterm ε) (φ.sample W ε) (φ.measurable_sample W ε)) (q ε)
    let μ (ε : ℝ) := physicalScreeningProductLaw P (logCutoff ε) (q ε)
    let e := torusOperatorMode 1 (0:Grid 4)
    let j (ε : ℝ) := ∫ ω,kernelPair (effectiveMarked (cutoffGreenLog m hm (c*ε)
      (terminalPhysicalClock c ε)) ((A ε).operator ω)) e e ∂μ ε
    let ref (ε : ℝ) : ℝ := (1-rgCoefficient*(coupling strength ε)^2*terminalPhysicalClock c ε)^(-(1/4:ℝ))
    (∀ᶠ ε in cutoffFilter, ∀ᵐ ω ∂μ ε,
      physicalScreeningGapAt m hm (terminalPhysicalRadius_pos ε) δ ((A ε).operator ω)) →
    (∀ᶠ ε in cutoffFilter, ‖j ε-(ref ε:ℂ)‖ ≤ C*markedResponseErrorRate strength p (logCutoff ε) (R ε)) →
    Tendsto (fun ε => ∫ ω,physicalTerminalConstantMarked m (R ε^2) hm
      (pow_pos (terminalPhysicalRadius_pos ε) 2) (A ε) ω ∂μ ε) cutoffFilter (𝓝 (responseFlow strength 1)) := by
  intro R A μ e j ref hGap hBound
  have hError := tendsto_markedResponse_reference_error_of_rate strength p logCutoff R tendsto_logCutoff_atTop
    tendsto_terminalPhysicalRadius_zero C j (fun ε => (ref ε:ℂ)) hBound
  exact tendsto_physicalTerminalConstantMarked_of_reference_error hm hδ hB hc hStrength hCrit
    φ W n q counterterm hGap hError

end FixedMass
