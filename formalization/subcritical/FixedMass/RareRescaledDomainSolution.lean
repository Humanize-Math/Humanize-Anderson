import FixedMass.RareCenteredPhysicalSquare
import FixedMass.RareMarkedChartRestriction
import FixedMass.RareRayleighCenteredSquare

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal InnerProductSpace FixedMass Topology ComplexConjugate

noncomputable section
namespace FixedMass

local instance rareResolvedGraphUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance rareResolvedGraphLpFact : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3500 in
theorem exists_rare_rescaled_screened_domain_solution (L : ℝ) [Fact (0 < L)]
    {m τ δ : ℝ} (hm : 0 < m) (hτ : 0 < τ) (hδ : 0 < δ)
    (U : UnitTorusOperator) (hU : ∀ x y, ⟪U x,y⟫_ℂ = ⟪x,U y⟫_ℂ)
    (hReal : ∀ f, unitTorusL2Conjugation (U f) = U (unitTorusL2Conjugation f))
    (hGap : ∀ u : UnitTorusDomain, (δ/τ)*‖(u : UnitTorusL2)‖^2 ≤
      (⟪(u : UnitTorusL2),screenedOperator m τ hm hτ U u⟫_ℂ).re)
    (f : EuclideanRealL2) :
    ∃ (p : UnitTorusDomain) (g : UnitTorusL2),
      unitTorusL2Conjugation (p : UnitTorusL2) = p ∧
      rareCenteredUnitRealification L (p : UnitTorusL2) =
        rareCenteredRealize (rareScaledScreenedInverse L m τ hm hτ U) f ∧
      ‖(p : UnitTorusL2)‖ ≤ (L^2*τ/δ)*‖f‖ ∧
      ‖g‖ ≤ L^2*‖f‖ ∧ screenedOperator m τ hm hτ U p = g ∧
      boundedPerturbedDomainOperator m (-U) p = g - freeCorrection m τ hm hτ p ∧
      ‖g-freeCorrection m τ hm hτ p‖ ≤ L^2*((1+δ⁻¹)*‖f‖) := by
  let J := rareTorusRescaling L
  let v := J.symm (rareCenteredComplexRestriction L f)
  let c := L^2
  let g : UnitTorusL2 := (c:ℂ) • v
  let R := screenedInverse m τ hm hτ U
  have hc : 0 ≤ c := sq_nonneg L
  have hv : J v = rareCenteredComplexRestriction L f := J.apply_symm_apply _
  have hvReal : unitTorusL2Conjugation v = v :=
    unitConjugation_eq_of_rescaling_complexify L v (rareCenteredTorusRestriction L f) hv
  have hgReal : unitTorusL2Conjugation g = g := by
    change unitTorusL2Conjugation ((c:ℂ) • v) = (c:ℂ) • v
    rw [unitTorusL2Conjugation_smul,Complex.conj_ofReal,hvReal]
  have hInv := screenedFactor_isUnit_of_positive_gap hm hτ (div_pos hδ hτ) U hU hGap
  have hR := screenedInverse_isDomainInverse hm hτ hInv
  let p : UnitTorusDomain := ⟨R g,hR.inDomain g⟩
  have hp : screenedOperator m τ hm hτ U p = g := hR.apply_inverse g
  have hRg (x : UnitTorusL2) : unitTorusL2Conjugation (R x) = R (unitTorusL2Conjugation x) := by
    rw [show R = _ from screenedInverse_eq_cutoff_add_effective hm hτ hInv]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.mul_apply,map_add,
      cutoffGreen_conjugation_commutes hm hτ,effectivePotential_conjugation_commutes hm hτ hInv hReal]
  have hvN : ‖v‖ ≤ ‖f‖ := by
    rw [show ‖v‖ = ‖rareCenteredComplexRestrictionCLM L f‖ by
      rw [rareCenteredComplexRestrictionCLM_apply]; exact J.symm.norm_map _]
    exact ((rareCenteredComplexRestrictionCLM L).le_opNorm _).trans
      ((mul_le_mul_of_nonneg_right (rareCenteredComplexRestrictionCLM_norm_le L) (norm_nonneg _)).trans_eq (one_mul _))
  have hgN : ‖g‖ ≤ c*‖f‖ := by
    rw [show g = (c:ℂ) • v from rfl,norm_smul,Complex.norm_real,Real.norm_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left hvN hc
  have hRn : ‖R‖ ≤ (δ/τ)⁻¹ := (screenedInverse_of_positive_gap hm hτ (div_pos hδ hτ) U hU hGap).2
  have hpN : ‖(p : UnitTorusL2)‖ ≤ (c*τ/δ)*‖f‖ := by
    change ‖R g‖ ≤ _
    exact ((R.le_opNorm _).trans
      (mul_le_mul hRn hgN (norm_nonneg _) (inv_nonneg.mpr (div_nonneg hδ.le hτ.le)))).trans_eq
      (by rw [inv_div]; ring)
  have hB : boundedPerturbedDomainOperator m (-U) p = g - freeCorrection m τ hm hτ p := by
    change bareDomainOperator m p + -(U p) = _
    change bareDomainOperator m p + freeCorrection m τ hm hτ p - U p = g at hp
    rw [← hp]
    abel
  refine ⟨p,g,?_,?_,hpN,hgN,hp,hB,?_⟩
  · change unitTorusL2Conjugation (R g) = R g
    rw [hRg,hgReal]
  · let Q := rareScaledScreenedInverse L m τ hm hτ U
    let E := centeredTorusL2Embedding L
    let Z := Complex.reCLM.compLpL 2 (volume : Measure (PAMTorus L))
    change E (Z (J (R g))) = E (Z (Q (rareTorusComplexify L (E.toContinuousLinearMap.adjoint f))))
    rw [← rareCenteredTorusRestriction_eq_adjoint]
    apply congrArg (fun z : PhysicalTorusL2 L ↦ E (Z z))
    change J (R g) = Q (rareCenteredComplexRestriction L f)
    rw [← hv,rareScaledScreenedInverse_apply]
    change J (R ((c:ℂ) • v)) = (c:ℂ) • J (R v)
    simp only [map_smul]
  · calc
      _ ≤ ‖g‖ + ‖freeCorrection m τ hm hτ p‖ := norm_sub_le _ _
      _ ≤ c*‖f‖ + τ⁻¹*((c*τ/δ)*‖f‖) := add_le_add hgN
        (((freeCorrection m τ hm hτ).le_opNorm _).trans
          (mul_le_mul (freeCorrection_norm_le hm hτ) hpN (norm_nonneg _) (inv_nonneg.mpr hτ.le)))
      _ = L^2*((1+δ⁻¹)*‖f‖) := by dsimp only [c]; field_simp [hτ.ne',hδ.ne']; ring

end FixedMass
