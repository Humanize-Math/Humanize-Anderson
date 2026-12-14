import FixedMass.RareCenteredGraphPairing
import FixedMass.RareCenteredLowFrequency
import FixedMass.RareMarkedReality

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal InnerProductSpace FixedMass ComplexConjugate Topology

noncomputable section
namespace FixedMass

local instance rareCenteredTestUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 3500 in
theorem rareCentered_exact_tested_equation (L : ℝ) [Fact (0 < L)]
    {m α τ b : ℝ} (hm : 0 < m) (hα₀ : 0 < α) (hα : α < 1) (hτ : 0 < τ) (hb : 0 < b)
    (U B : UnitTorusOperator) (hInv : IsUnit (1 - U*cutoffGreen m τ hm hτ))
    (hU : ∀ x y, ⟪U x,y⟫_ℂ = ⟪x,U y⟫_ℂ)
    (hReal : ∀ f, unitTorusL2Conjugation (U f) = U (unitTorusL2Conjugation f))
    (u : UnitTorusDomain) (f k : UnitTorusL2)
    (hu : unitTorusL2Conjugation (u : UnitTorusL2) = u) (hk : unitTorusL2Conjugation k = k)
    (hEq : screenedOperator m b hm hb (U-B) u = f) :
    let E := rareCenteredUnitRealification L
    let J (g : UnitTorusL2) := (L^2)⁻¹ • E g
    let K := cutoffGreen m τ hm hτ
    let V := effectivePotential K U
    let Q := freeCorrection m b hm hb
    let S := terminalSmoothing α τ hα₀.le hτ
    let H := rareCompensatedHeat α m τ hα hτ
    let W := (1+K*V)*S
    ⟪E (S k),J (bareDomainOperator m u)⟫_ℝ + ⟪E (S k),J (Q u)⟫_ℝ =
      ⟪E (S k),J f⟫_ℝ - ⟪E (W k),J (B u)⟫_ℝ +
      ⟪J ((S*V*S) k),E (H u)⟫_ℝ + ⟪E ((W-S) k),J (f-Q u)⟫_ℝ := by
  intro E J K V Q S H W
  have hS (v : UnitTorusL2) : unitTorusL2Conjugation (S v) = S (unitTorusL2Conjugation v) :=
    terminalSmoothing_conjugation_commutes hα₀ hτ v
  have hK (v : UnitTorusL2) : unitTorusL2Conjugation (K v) = K (unitTorusL2Conjugation v) :=
    cutoffGreen_conjugation_commutes hm hτ v
  have hV (v : UnitTorusL2) : unitTorusL2Conjugation (V v) = V (unitTorusL2Conjugation v) :=
    effectivePotential_conjugation_commutes hm hτ hInv hReal v
  have hSk : unitTorusL2Conjugation (S k) = S k := (hS k).trans (congrArg (S ·) hk)
  have hWk : unitTorusL2Conjugation (W k) = W k := by
    change unitTorusL2Conjugation (S k+K (V (S k))) = _
    rw [map_add,hK,hV,hSk]
    rfl
  have hDk : unitTorusL2Conjugation ((W-S) k) = (W-S) k := by
    rw [ContinuousLinearMap.sub_apply,map_sub,hWk,hSk]
  have hT : unitTorusL2Conjugation ((S*V*S) k) = (S*V*S) k := by
    simp only [ContinuousLinearMap.mul_apply,hS,hV,hk]
  have h := screened_exact_equation_test hm hα₀.le hα hτ hb U B hInv hU u f k hEq
  have hRe := congrArg Complex.re h
  rw [inner_add_right] at hRe
  simp only [Complex.add_re,Complex.sub_re] at hRe
  have hScale := congrArg (fun x : ℝ ↦ (L^2)⁻¹ * x) hRe
  dsimp only [J]
  simp only [real_inner_smul_right,real_inner_smul_left]
  rw [rareCenteredUnitRealification_inner_left L (S k) _ hSk,rareCenteredUnitRealification_inner_left L (S k) _ hSk,
    rareCenteredUnitRealification_inner_left L (S k) _ hSk,rareCenteredUnitRealification_inner_left L (W k) _ hWk,
    rareCenteredUnitRealification_inner_left L ((S*V*S) k) _ hT,
    rareCenteredUnitRealification_inner_left L ((W-S) k) _ hDk]
  change (L^2)⁻¹*(⟪S k,bareDomainOperator m u⟫_ℂ).re+(L^2)⁻¹*(⟪S k,Q u⟫_ℂ).re =
    (L^2)⁻¹*(⟪S k,f⟫_ℂ).re-(L^2)⁻¹*(⟪W k,B u⟫_ℂ).re+
      (L^2)⁻¹*(⟪(S*V*S) k,H u⟫_ℂ).re+(L^2)⁻¹*(⟪(W-S) k,f-Q u⟫_ℂ).re
  simpa only [mul_add,mul_sub] using hScale

end FixedMass
