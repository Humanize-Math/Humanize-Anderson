import FixedMass.RareRescaledLowFrequency
import FixedMass.RareCenteredPhysicalPairing
import FixedMass.RareMarkedReality
import FixedMass.RareRayleighCenteredSquare

open Filter Function MeasureTheory PAM4D
open scoped ENNReal InnerProductSpace FixedMass ComplexConjugate Topology

noncomputable section
namespace FixedMass

local instance rareCenteredLowUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem rareCenteredScale_apply (L : ℝ) [Fact (0 < L)] (A : UnitTorusOperator)
    (u : UnitTorusL2) (hu : unitTorusL2Conjugation u = u) (c : ℝ) :
    rareCenteredRealize (((c:ℂ) • rareTransportOperator L A) : PhysicalTorusOperator L)
      (rareCenteredUnitRealification L u) = c • rareCenteredUnitRealification L (A u) := by
  rw [rareCenteredUnitRealification_apply_realize L _ u hu,ContinuousLinearMap.smul_apply,
    rareTransportOperator_apply]
  change centeredTorusL2Embedding L
    ((Complex.reCLM.compLpL 2 _) (c • rareTorusRescaling L (A u))) = _
  rw [map_smul,map_smul]
  rfl

theorem rareCenteredUnitRealification_apply_transport (L : ℝ) [Fact (0 < L)]
    (A : UnitTorusOperator) (u : UnitTorusL2) (hu : unitTorusL2Conjugation u = u) :
    rareCenteredRealize (rareTransportOperator L A) (rareCenteredUnitRealification L u) =
      rareCenteredUnitRealification L (A u) := by
  rw [rareCenteredUnitRealification_apply_realize L _ u hu,rareTransportOperator_apply]
  rfl

private theorem rareCompensatedHeat_conjugation_commutes {m α τ : ℝ}
    (hα : α < 1) (hτ : 0 < τ) (u : UnitTorusL2) :
    unitTorusL2Conjugation (rareCompensatedHeat α m τ hα hτ u) =
      rareCompensatedHeat α m τ hα hτ (unitTorusL2Conjugation u) := by
  let t := (1-α)*τ
  have ht : 0 < t := mul_pos (sub_pos.mpr hα) hτ
  have hM : massiveHeat m t ht = (Real.exp (-(t*m)):ℂ) • terminalSmoothing 1 t zero_le_one ht := by
    ext f : 1
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    simp only [massiveHeat_repr, ContinuousLinearMap.smul_apply,map_smul,lp.coeFn_smul,Pi.smul_apply,
      smul_eq_mul,terminalSmoothing_repr,one_mul,← mul_assoc,← Complex.ofReal_mul,← Real.exp_add,
      freeHeatSymbol,massiveFrequency]
    congr 3
    ring
  change unitTorusL2Conjugation ((Real.exp (-(α*τ*m)):ℂ) • massiveHeat m t ht u) =
    (Real.exp (-(α*τ*m)):ℂ) • massiveHeat m t ht (unitTorusL2Conjugation u)
  rw [hM]
  simp only [ContinuousLinearMap.smul_apply,unitTorusL2Conjugation_smul,Complex.conj_ofReal,
    terminalSmoothing_conjugation_commutes zero_lt_one ht]

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 3500 in
theorem rareCentered_low_smoothed_identity_of_later_solution (L : ℝ) [Fact (0 < L)]
    {m α τ b : ℝ} (hm : 0 < m) (hα₀ : 0 < α) (hα : α < 1) (hτ : 0 < τ) (hb : 0 < b)
    (U B : UnitTorusOperator) (hInv : IsUnit (1 - U * cutoffGreen m τ hm hτ))
    (hU : ∀ u, unitTorusL2Conjugation (U u) = U (unitTorusL2Conjugation u))
    (u : UnitTorusDomain) (f : UnitTorusL2) (hu : unitTorusL2Conjugation (u : UnitTorusL2) = u)
    (hEq : screenedOperator m b hm hb (U-B) u = f) :
    let hL := (Fact.out : 0 < L)
    let s := L^2*τ
    let hs := mul_pos (sq_pos_of_pos hL) hτ
    let m₀ := m/L^2
    let hm₀ := div_pos hm (sq_pos_of_pos hL)
    let y := rareCenteredUnitRealification L (u : UnitTorusL2)
    let H := rareCenteredRealize (rareTorusCompensatedHeat (L := L) α m₀ s hα hs)
    let A := rareCenteredRealize (rareScaledSmoothedPotential L m α τ hm hα₀.le hτ U)
    let R := rareCenteredUnitRealification L ((terminalSmoothing α τ hα₀.le hτ *
      screenedInverse m τ hm hτ U) (f-freeCorrection m b hm hb u-B u))
    rareCenteredRealize (rareTorusHeatBand L m₀ α s hα₀.le hs.le) y =
      rareCenteredRealize (rareTorusCutoffGreen L m₀ s hm₀ hs) (A (H y)) + R := by
  intro hL s hs m₀ hm₀ y H A R
  let S := terminalSmoothing α τ hα₀.le hτ
  let K := cutoffGreen m τ hm hτ
  let P := massiveHeat m τ hτ
  let V := effectivePotential K U
  let W := S*V*S
  let H₀ := rareCompensatedHeat α m τ hα hτ
  let E := rareCenteredUnitRealification L
  let c := L^2
  have hc : 0 < c := sq_pos_of_pos hL
  have hH : H y = E (H₀ u) := by
    change rareCenteredRealize (rareTorusCompensatedHeat (L := L) α m₀ s hα hs) (E u) = _
    rw [← rareTorusCompensatedHeat_rescale L hα hτ]
    exact rareCenteredUnitRealification_apply_transport L H₀ u hu
  have hH₀ : unitTorusL2Conjugation (H₀ u) = H₀ u := by
    rw [rareCompensatedHeat_conjugation_commutes hα hτ,hu]
  have hW : unitTorusL2Conjugation (W (H₀ u)) = W (H₀ u) := by
    dsimp only [W,V,K,S]
    simp only [ContinuousLinearMap.mul_apply,terminalSmoothing_conjugation_commutes hα₀ hτ,
      effectivePotential_conjugation_commutes hm hτ hInv hU,hH₀]
  have hA : A (H y) = c⁻¹ • E (W (H₀ u)) := by
    rw [hH]
    change rareCenteredRealize (((c:ℂ)⁻¹) • rareTransportOperator L W) (E (H₀ u)) = _
    rw [← Complex.ofReal_inv]
    exact rareCenteredScale_apply L W (H₀ u) hH₀ c⁻¹
  have hK : rareTorusCutoffGreen L m₀ s hm₀ hs = (c:ℂ) • rareTransportOperator L K := by
    ext g : 1
    obtain ⟨p,rfl⟩ := (rareTorusRescaling L).surjective g
    rw [ContinuousLinearMap.smul_apply,rareTransportOperator_apply]
    exact rareTorusCutoffGreen_rescale L hm hτ p
  have hProd : rareCenteredRealize (rareTorusCutoffGreen L m₀ s hm₀ hs) (A (H y)) =
      E (K (W (H₀ u))) := by
    rw [hA,hK,map_smul,rareCenteredScale_apply L K _ hW,smul_smul,inv_mul_cancel₀ hc.ne',one_smul]
  have hBand : rareCenteredRealize (rareTorusHeatBand L m₀ α s hα₀.le hs.le) y =
      E (S u-S (P u)) := by
    change rareCenteredRealize (rareTorusHeatBand L m₀ α s hα₀.le hs.le) (E u) = _
    rw [← rareTorusHeatBand_rescale L hα₀.le hτ,rareCenteredUnitRealification_apply_transport L _ u hu]
    simp only [ContinuousLinearMap.mul_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,map_sub]
    rfl
  rw [hBand,hProd]
  have h := screened_low_smoothed_identity_of_later_solution hm hα₀.le hα hτ hb U B hInv u f hEq
  have h' := congrArg E h
  rw [map_add] at h'
  exact h'

end FixedMass
