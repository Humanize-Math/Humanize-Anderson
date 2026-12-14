import FixedMass.RareRayleighSquare
import FixedMass.RareRayleighPhysicalNorm

/-! The retained Rayleigh square in the physical rescaled coordinates. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000

def rareScaledScreenedInverse (L m τ : ℝ) [Fact (0 < L)] (hm : 0 < m) (hτ : 0 < τ)
    (U : UnitTorusOperator) : PhysicalTorusOperator L :=
  ((L^2 : ℝ) : ℂ) • rareTransportOperator L (screenedInverse m τ hm hτ U)

theorem rareScaledScreenedInverse_apply (L m τ : ℝ) [Fact (0 < L)] (hm : 0 < m) (hτ : 0 < τ)
    (U : UnitTorusOperator) (f : UnitTorusL2) :
    rareScaledScreenedInverse L m τ hm hτ U (rareTorusRescaling L f) =
      ((L^2 : ℝ) : ℂ) • rareTorusRescaling L (screenedInverse m τ hm hτ U f) := by
  rw [rareScaledScreenedInverse,ContinuousLinearMap.smul_apply,rareTransportOperator_apply]

theorem rareScaledScreenedInverse_mul_correction (L : ℝ) [Fact (0 < L)] {m τ : ℝ}
    (hm : 0 < m) (hτ : 0 < τ) (U : UnitTorusOperator) :
    rareScaledScreenedInverse L m τ hm hτ U *
      rareTorusCorrection L (m/L^2) (L^2*τ) (div_pos hm (sq_pos_of_pos (Fact.out : 0 < L)))
        (mul_pos (sq_pos_of_pos (Fact.out : 0 < L)) hτ) =
      rareTransportOperator L (screenedInverse m τ hm hτ U * freeCorrection m τ hm hτ) := by
  have hL : 0 < (L^2 : ℝ) := sq_pos_of_pos (Fact.out : 0 < L)
  have hc : ((L^2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  ext f : 1
  obtain ⟨g,rfl⟩ := (rareTorusRescaling L).surjective f
  rw [ContinuousLinearMap.mul_apply,rareTorusCorrection_rescale L hm hτ,map_smul,
    rareScaledScreenedInverse_apply,smul_smul,Complex.ofReal_inv,inv_mul_cancel₀ hc,one_smul,
    rareTransportOperator_apply,ContinuousLinearMap.mul_apply]

theorem graphScreenedEnergy_scaled_rayleigh_square {m τ b δ E L : ℝ}
    [Fact (0 < L)] (hm : 0 < m) (hτ : 0 < τ) (hb : 0 < b)
    (U B : UnitTorusOperator) (hInv : IsUnit (1 - U * cutoffGreen m τ hm hτ))
    (hU : ∀ x y, ⟪U x,y⟫_ℂ = ⟪x,U y⟫_ℂ)
    (hB : ∀ x, 0 ≤ (⟪x,B x⟫_ℂ).re)
    (hGap : ∀ u : UnitTorusDomain, (δ/τ) * ‖(u : UnitTorusL2)‖ ^ 2 ≤
      (⟪(u : UnitTorusL2),screenedOperator m τ hm hτ U u⟫_ℂ).re)
    {G : Set UnitTorus} {p : UnitTorusH1Ambient} (hp : p ∈ unitTorusH10 G)
    (hEnergy : (L^2)⁻¹ * graphScreenedEnergy m b hm hb (U-B) p ≤ E)
    (ψ : PhysicalTorusL2 L) :
    let c := L^2
    let hc : 0 < c := sq_pos_of_pos (Fact.out : 0 < L)
    let u := rareTorusRescaling L p.1
    let R := rareScaledScreenedInverse L m τ hm hτ U
    let Cη := rareTorusCorrection L (m/c) (c*τ) (div_pos hm hc) (mul_pos hc hτ)
    let Cb := rareTorusCorrection L (m/c) (c*b) (div_pos hm hc) (mul_pos hc hb)
    2*(⟪u,ψ⟫_ℂ).re - (⟪ψ,R ψ⟫_ℂ).re - (⟪u,(Cη-Cb) u⟫_ℂ).re +
      (δ/(c*τ))*‖u-R ψ‖ ^ (2 : ℕ) ≤ E := by
  intro c hc u R Cη Cb
  let F := rareTorusRescaling L
  let v := F.symm ψ
  let φ : UnitTorusL2 := (c : ℂ) • v
  let R₀ := screenedInverse m τ hm hτ U
  let C₀ := freeCorrection m τ hm hτ-freeCorrection m b hm hb
  have hψ : F v = ψ := F.apply_symm_apply ψ
  have hR : R ψ = F (R₀ φ) := by
    change rareScaledScreenedInverse L m τ hm hτ U ψ = _
    rw [← hψ,rareScaledScreenedInverse_apply]
    simp only [φ,R₀,map_smul]
    rfl
  have h₁ : (⟪p.1,φ⟫_ℂ).re = c*(⟪u,ψ⟫_ℂ).re := by
    rw [show φ = (c : ℂ) • v from rfl,inner_smul_right,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    change c*(⟪p.1,v⟫_ℂ).re = c*(⟪F p.1,ψ⟫_ℂ).re
    rw [← hψ,F.inner_map_map]
  have h₂ : (⟪φ,R₀ φ⟫_ℂ).re = c*(⟪ψ,R ψ⟫_ℂ).re := by
    rw [hR,← hψ,F.inner_map_map]
    change (⟪(c : ℂ) • v,R₀ φ⟫_ℂ).re = _
    rw [inner_smul_left,Complex.conj_ofReal,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  have hC : (Cη-Cb) u = (c⁻¹ : ℝ) • F (C₀ p.1) := by
    change (rareTorusCorrection L (m/c) (c*τ) (div_pos hm hc) (mul_pos hc hτ) -
      rareTorusCorrection L (m/c) (c*b) (div_pos hm hc) (mul_pos hc hb)) (F p.1) = _
    rw [ContinuousLinearMap.sub_apply,rareTorusCorrection_rescale L hm hτ,rareTorusCorrection_rescale L hm hb]
    change ((c⁻¹ : ℝ) : ℂ) • F (freeCorrection m τ hm hτ p.1) -
      ((c⁻¹ : ℝ) : ℂ) • F (freeCorrection m b hm hb p.1) =
      ((c⁻¹ : ℝ) : ℂ) • F ((freeCorrection m τ hm hτ-freeCorrection m b hm hb) p.1)
    rw [ContinuousLinearMap.sub_apply,map_sub,smul_sub]
  have h₃ : (⟪p.1,C₀ p.1⟫_ℂ).re = c*(⟪u,(Cη-Cb) u⟫_ℂ).re := by
    rw [hC]
    change _ = c * (⟪F p.1,((c⁻¹ : ℝ) : ℂ) • F (C₀ p.1)⟫_ℂ).re
    rw [inner_smul_right,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      F.inner_map_map,← mul_assoc,mul_inv_cancel₀ hc.ne',one_mul]
  have h₄ : ‖p.1-R₀ φ‖ = ‖u-R ψ‖ := by
    rw [hR]
    change _ = ‖F p.1-F (R₀ φ)‖
    rw [← map_sub,F.norm_map]
  have hSquare := graphScreenedEnergy_rayleigh_square_of_later hm hτ hb U B hInv hU hB hGap hp φ
  change 2*(⟪p.1,φ⟫_ℂ).re-(⟪φ,R₀ φ⟫_ℂ).re-(⟪p.1,C₀ p.1⟫_ℂ).re +
    (δ/τ)*‖p.1-R₀ φ‖ ^ (2 : ℕ) ≤ graphScreenedEnergy m b hm hb (U-B) p at hSquare
  rw [h₁,h₂,h₃,h₄] at hSquare
  have hCoeff : (δ/τ) = c*(δ/(c*τ)) := by field_simp [hc.ne',hτ.ne']; ring
  rw [hCoeff] at hSquare
  have hScale : c⁻¹ * graphScreenedEnergy m b hm hb (U-B) p ≤ E := hEnergy
  have hLow := (le_of_mul_le_mul_left (show c * (2*(⟪u,ψ⟫_ℂ).re - (⟪ψ,R ψ⟫_ℂ).re -
      (⟪u,(Cη-Cb) u⟫_ℂ).re + (δ/(c*τ))*‖u-R ψ‖ ^ (2 : ℕ)) ≤
      c*(c⁻¹ * graphScreenedEnergy m b hm hb (U-B) p) by
        rw [← mul_assoc,mul_inv_cancel₀ hc.ne',one_mul,mul_add,mul_sub,mul_sub]
        convert hSquare using 1
        ring) hc)
  exact hLow.trans hScale

end FixedMass
