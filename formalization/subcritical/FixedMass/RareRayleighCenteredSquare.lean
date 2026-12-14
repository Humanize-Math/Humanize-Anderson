import FixedMass.RareRayleighRescaledSquare
import FixedMass.RareRayleighLimitPairings

/-! The finite Rayleigh inequality with its three test pairings in the
common real space of the rescaled weak limit. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000
set_option maxRecDepth 3000

theorem rareScaledScreenedInverse_norm_le {m τ δ L : ℝ} [Fact (0 < L)]
    (hm : 0 < m) (hτ : 0 < τ) (hδ : 0 < δ) (U : UnitTorusOperator)
    (hU : ∀ x y, ⟪U x,y⟫_ℂ = ⟪x,U y⟫_ℂ)
    (hGap : ∀ u : UnitTorusDomain, (δ/τ) * ‖(u : UnitTorusL2)‖ ^ 2 ≤
      (⟪(u : UnitTorusL2),screenedOperator m τ hm hτ U u⟫_ℂ).re) :
    ‖rareScaledScreenedInverse L m τ hm hτ U‖ ≤ (L^2*τ)/δ := by
  have hL : 0 ≤ L^2 := sq_nonneg L
  have hR := (screenedInverse_of_positive_gap hm hτ (div_pos hδ hτ) U hU hGap).2
  have hAux : ‖rareTransportOperator L (screenedInverse m τ hm hτ U)‖ ≤ (δ/τ)⁻¹ := by
    rw [rareTransportOperator_norm]
    exact hR
  refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg (mul_nonneg hL hτ.le) hδ.le) fun f => ?_
  rw [rareScaledScreenedInverse,ContinuousLinearMap.smul_apply,norm_smul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg hL,
    show L^2*τ/δ = L^2*(δ/τ)⁻¹ by rw [inv_div,mul_div_assoc]]
  exact (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ f).trans
    (mul_le_mul_of_nonneg_right hAux (norm_nonneg _))) hL).trans_eq (mul_assoc _ _ _).symm

theorem graphScreenedEnergy_centered_rayleigh_square {m τ b δ E L : ℝ}
    [Fact (0 < L)] (hm : 0 < m) (hτ : 0 < τ) (hb : 0 < b)
    (U B : UnitTorusOperator) (hInv : IsUnit (1 - U * cutoffGreen m τ hm hτ))
    (hU : ∀ x y, ⟪U x,y⟫_ℂ = ⟪x,U y⟫_ℂ)
    (hB : ∀ x, 0 ≤ (⟪x,B x⟫_ℂ).re)
    (hGap : ∀ u : UnitTorusDomain, (δ/τ) * ‖(u : UnitTorusL2)‖ ^ 2 ≤
      (⟪(u : UnitTorusL2),screenedOperator m τ hm hτ U u⟫_ℂ).re)
    {G : Set UnitTorus} {p : UnitTorusH1Ambient} (hp : p ∈ unitTorusH10 G)
    (hEnergy : (L^2)⁻¹ * graphScreenedEnergy m b hm hb (U-B) p ≤ E)
    (e : EuclideanRealL2) (he₁ : centeredTorusL2Embedding L (rareCenteredTorusRestriction L e) = e)
    (he₂ : rareTorusRescaling L p.1 = rareCenteredComplexRestriction L e)
    (φ : EuclideanRealL2) :
    let c := L^2
    let hc : 0 < c := sq_pos_of_pos (Fact.out : 0 < L)
    let R := rareScaledScreenedInverse L m τ hm hτ U
    let Cη := rareTorusCorrection L (m/c) (c*τ) (div_pos hm hc) (mul_pos hc hτ)
    let Cb := rareTorusCorrection L (m/c) (c*b) (div_pos hm hc) (mul_pos hc hb)
    2*⟪e,φ⟫_ℝ - ⟪φ,rareCenteredRealize R φ⟫_ℝ -
      ⟪e,(rareCenteredRealize Cη-rareCenteredRealize Cb) e⟫_ℝ +
      (δ/(c*τ))*‖rareCenteredComplexRestriction L e-R (rareCenteredComplexRestriction L φ)‖ ^ (2 : ℕ)
      ≤ E := by
  intro c hc R Cη Cb
  let ψ := rareCenteredComplexRestriction L φ
  have h := graphScreenedEnergy_scaled_rayleigh_square hm hτ hb U B hInv hU hB hGap hp hEnergy ψ
  change 2*(⟪rareTorusRescaling L p.1,ψ⟫_ℂ).re - (⟪ψ,R ψ⟫_ℂ).re -
    (⟪rareTorusRescaling L p.1,(Cη-Cb) (rareTorusRescaling L p.1)⟫_ℂ).re +
    (δ/(c*τ))*‖rareTorusRescaling L p.1-R ψ‖ ^ (2 : ℕ) ≤ E at h
  rw [he₂,rareCenteredComplexRestriction_inner_of_centered he₁ φ,
    ← rareCenteredRealize_inner_eq_restriction R φ φ,
    ← rareCenteredRealize_inner_eq_restriction (Cη-Cb) e e,map_sub] at h
  exact h

end FixedMass
