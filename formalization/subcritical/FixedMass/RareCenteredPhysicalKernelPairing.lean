import FixedMass.RareCenteredPhysicalProbeApprox
import FixedMass.RareRayleighRescaledSquare

/-! Exact scalar normalization for the physical effective and marked
kernels tested at centered chart points. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass InnerProductSpace ComplexConjugate

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem unitConjugation_real_smul (c : ℝ) (f : UnitTorusL2)
    (hf : unitTorusL2Conjugation f = f) :
    unitTorusL2Conjugation ((c:ℂ) • f) = ((c:ℂ) • f) := by
  rw [unitTorusL2Conjugation_smul,Complex.conj_ofReal,hf]

theorem rareCenteredUnitRealification_scaled_pairing (L : ℝ) [Fact (0 < L)]
    (a b c : ℝ) (A : UnitTorusOperator) (f g : UnitTorusL2)
    (hf : unitTorusL2Conjugation f = f) (hg : unitTorusL2Conjugation g = g) :
    ⟪rareCenteredUnitRealification L ((a:ℂ) • f),
      rareCenteredRealize ((c:ℂ) • rareTransportOperator L A)
        (rareCenteredUnitRealification L ((b:ℂ) • g))⟫_ℝ =
      (a*c*b)*(⟪f,A g⟫_ℂ).re := by
  rw [rareCenteredUnitRealification_pairing L _ _ _ (unitConjugation_real_smul a f hf)
    (unitConjugation_real_smul b g hg)]
  simp only [ContinuousLinearMap.smul_apply,rareTransportOperator_apply,map_smul,smul_smul,
    inner_smul_left,inner_smul_right,Complex.conj_ofReal,(rareTorusRescaling L).inner_map_map,
    ← Complex.ofReal_mul,← mul_assoc,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  ring

theorem rareCenteredUnitRealification_scaled_inner (L : ℝ) [Fact (0 < L)]
    (a b : ℝ) (f g : UnitTorusL2)
    (hf : unitTorusL2Conjugation f = f) (hg : unitTorusL2Conjugation g = g) :
    ⟪rareCenteredUnitRealification L ((a:ℂ) • f),rareCenteredUnitRealification L ((b:ℂ) • g)⟫_ℝ =
      (a*b)*(⟪f,g⟫_ℂ).re := by
  have h := rareCenteredUnitRealification_scaled_pairing L a b 1 (1:UnitTorusOperator) f g hf hg
  have hId : rareTransportOperator L (1:UnitTorusOperator) = 1 := by
    ext x : 1
    obtain ⟨y,rfl⟩ := (rareTorusRescaling L).surjective x
    rw [rareTransportOperator_apply,ContinuousLinearMap.one_apply,ContinuousLinearMap.one_apply]
  rw [hId,Complex.ofReal_one,one_smul,rareCenteredUnitRealification_apply_realize L _ _ (unitConjugation_real_smul b g hg)] at h
  simp only [ContinuousLinearMap.one_apply,mul_one] at h
  exact h

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 3000 in
theorem rareCenteredUnitCutoffProbe_effectivePotential_pairing (L : ℝ) [Fact (0 < L)] {m τ s : ℝ}
    (hm : 0 < m) (hτ : 0 < τ) (hs : 0 < s) {U : UnitTorusOperator}
    (hInv : IsUnit (1 - U * cutoffGreen m τ hm hτ)) (x y : Coordinates 4) :
    let r := L⁻¹
    let ht := mul_pos (pow_pos (inv_pos.mpr (Fact.out : 0 < L)) 2) hs
    let V := effectivePotential (cutoffGreen m τ hm hτ) U
    let P := rareCenteredUnitCutoffProbe L hm hτ hs
    let H := rareCenteredUnitHeatVector L hs
    let R := rareCenteredRealize (rareScaledScreenedInverse L m τ hm hτ U)
    r^6*(physicalHeatSmoothedKernel ht V (torusProjection4 1 (r • x),torusProjection4 1 (r • y))).re =
      ⟪P x,R (P y)⟫_ℝ-⟪P x,H y⟫_ℝ := by
  intro r ht V P H R
  let w (a : Coordinates 4) := rarePhysicalCutoffHeatProbe hm hτ ht (torusProjection4 1 (r • a))
  let q (a : Coordinates 4) := physicalHeatVector ht (torusProjection4 1 (r • a))
  let K := cutoffGreen m τ hm hτ
  let R₀ := screenedInverse m τ hm hτ U
  have hW (a : Coordinates 4) : unitTorusL2Conjugation (w a) = w a :=
    rarePhysicalCutoffHeatProbe_conjugation_eq hm hτ ht _
  have hQ (a : Coordinates 4) : unitTorusL2Conjugation (q a) = q a :=
    physicalHeatVector_conjugation_eq ht _
  have hScaleR : r^4*L^2*r^4 = r^6 := by
    dsimp only [r]
    field_simp [(Fact.out : 0 < L).ne'] <;> ring
  have hScaleK : r^4*r^2 = r^6 := by ring
  have h₁ := rareCenteredUnitRealification_scaled_pairing L (r^4) (r^4) (L^2) R₀ (w x) (w y) (hW x) (hW y)
  have h₂ := rareCenteredUnitRealification_scaled_inner L (r^4) (r^2) (w x) (q y) (hW x) (hQ y)
  rw [hScaleR] at h₁
  rw [hScaleK] at h₂
  change ⟪P x,R (P y)⟫_ℝ = _ at h₁
  change ⟪P x,H y⟫_ℝ = _ at h₂
  rw [physicalHeatSmoothedKernel_effectivePotential_eq_cutoff_probes hm hτ ht hInv,h₁,h₂]
  change r^6*(⟪w x,R₀ (w y)-K (w y)⟫_ℂ).re =
    r^6*(⟪w x,R₀ (w y)⟫_ℂ).re-r^6*(⟪w x,q y⟫_ℂ).re
  rw [show K (w y) = q y from cutoffGreen_rarePhysicalCutoffHeatProbe hm hτ ht _,inner_sub_right,Complex.sub_re]
  ring

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 3000 in
theorem rareCenteredUnitCutoffProbe_effectiveMarked_pairing (L : ℝ) [Fact (0 < L)] {m τ s : ℝ}
    (hm : 0 < m) (hτ : 0 < τ) (hs : 0 < s) {U : UnitTorusOperator}
    (hInv : IsUnit (1 - U * cutoffGreen m τ hm hτ))
    (hU : ∀ a b, ⟪U a,b⟫_ℂ = ⟪a,U b⟫_ℂ) (x y : Coordinates 4) :
    let r := L⁻¹
    let ht := mul_pos (pow_pos (inv_pos.mpr (Fact.out : 0 < L)) 2) hs
    let J := effectiveMarked (cutoffGreen m τ hm hτ) U
    let P := rareCenteredUnitCutoffProbe L hm hτ hs
    let R := rareScaledScreenedInverse L m τ hm hτ U
    r^4*(physicalHeatSmoothedKernel ht J (torusProjection4 1 (r • x),torusProjection4 1 (r • y))).re =
      ⟪P x,rareCenteredRealize (R*R) (P y)⟫_ℝ := by
  intro r ht J P R
  let R₀ := screenedInverse m τ hm hτ U
  let w (a : Coordinates 4) := rarePhysicalCutoffHeatProbe hm hτ ht (torusProjection4 1 (r • a))
  have hW (a : Coordinates 4) : unitTorusL2Conjugation (w a) = w a :=
    rarePhysicalCutoffHeatProbe_conjugation_eq hm hτ ht _
  have hSq : R*R = ((L^4:ℝ):ℂ) • rareTransportOperator L (R₀*R₀) := by
    dsimp only [R,R₀,rareScaledScreenedInverse]
    rw [smul_mul_assoc,mul_smul_comm,smul_smul,← Complex.ofReal_mul,rareTransportOperator_mul]
    congr 2
    ring
  have hScale : r^4*L^4*r^4 = r^4 := by
    dsimp only [r]
    field_simp [(Fact.out : 0 < L).ne'] <;> ring
  have h := rareCenteredUnitRealification_scaled_pairing L (r^4) (r^4) (L^4) (R₀*R₀) (w x) (w y) (hW x) (hW y)
  rw [hScale,← hSq] at h
  change ⟪P x,rareCenteredRealize (R*R) (P y)⟫_ℝ =
    r^4*(⟪w x,(R₀*R₀) (w y)⟫_ℂ).re at h
  rw [h,physicalHeatSmoothedKernel_effectiveMarked_eq_cutoff_probes hm hτ ht hInv hU]

end FixedMass
