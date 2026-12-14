import FixedMass.RareCenteredPhysicalPairing

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal InnerProductSpace FixedMass ComplexConjugate

noncomputable section
namespace FixedMass

local instance rareCenteredGraphPairingUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem rareTorusRealPart_inner_eq_re {L : ℝ} [Fact (0 < L)]
    (x : TorusRealL2 L) (g : PhysicalTorusL2 L) :
    ⟪x,(Complex.reCLM.compLpL 2 (volume : Measure (PAMTorus L))) g⟫_ℝ =
      (⟪rareTorusComplexify L x,g⟫_ℂ).re := by
  let v := (Complex.reCLM.compLpL 2 (volume : Measure (PAMTorus L))) g
  let j := rareTorusComplexify L x
  have hj : ⇑j =ᵐ[(volume : Measure (PAMTorus L))] fun z => (x z : ℂ) :=
    Complex.ofRealCLM.coeFn_compLpL x
  have hv : ⇑v =ᵐ[(volume : Measure (PAMTorus L))] fun z => (g z).re :=
    Complex.reCLM.coeFn_compLpL g
  rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
  have hInt : Integrable (fun z : PAMTorus L => ⟪j z,g z⟫_ℂ) := MeasureTheory.L2.integrable_inner j g
  change (∫ z : PAMTorus L, ⟪x z,v z⟫_ℝ) = (∫ z : PAMTorus L, ⟪j z,g z⟫_ℂ).re
  refine Eq.trans ?_ (integral_re hInt)
  apply integral_congr_ae
  filter_upwards [hj,hv] with z h₁ h₂
  rw [h₁,h₂,RCLike.inner_apply',RCLike.conj_to_real]
  rw [RCLike.inner_apply' (𝕜 := ℂ)]
  change _ = (conj (x z : ℂ) * g z).re
  rw [Complex.conj_ofReal,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

theorem rareCenteredUnitRealification_inner_left (L : ℝ) [Fact (0 < L)]
    (u v : UnitTorusL2) (hu : unitTorusL2Conjugation u = u) :
    ⟪rareCenteredUnitRealification L u,rareCenteredUnitRealification L v⟫_ℝ = (⟪u,v⟫_ℂ).re := by
  let J := rareTorusRescaling L
  let E := centeredTorusL2Embedding L
  let R := Complex.reCLM.compLpL 2 (volume : Measure (PAMTorus L))
  change ⟪E (R (J u)),E (R (J v))⟫_ℝ = _
  rw [E.inner_map_map,rareTorusRealPart_inner_eq_re]
  change (⟪rareTorusComplexify L (R (J u)),J v⟫_ℂ).re = _
  rw [rareRescaledRealPart_complexify L u hu,J.inner_map_map]

theorem rareCenteredUnitRealification_inner_right (L : ℝ) [Fact (0 < L)]
    (u v : UnitTorusL2) (hv : unitTorusL2Conjugation v = v) :
    ⟪rareCenteredUnitRealification L u,rareCenteredUnitRealification L v⟫_ℝ = (⟪u,v⟫_ℂ).re := by
  rw [real_inner_comm,rareCenteredUnitRealification_inner_left L v u hv]
  rw [← Complex.conj_re ⟪v,u⟫_ℂ,inner_conj_symm]

theorem rareCenteredUnitRealification_norm_eq (L : ℝ) [Fact (0 < L)]
    (u : UnitTorusL2) (hu : unitTorusL2Conjugation u = u) :
    ‖rareCenteredUnitRealification L u‖ = ‖u‖ := by
  have h := rareCenteredUnitRealification_inner_left L u u hu
  have hSelf : (⟪u,u⟫_ℂ).re = ‖u‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) u
  rw [real_inner_self_eq_norm_sq,hSelf] at h
  exact le_antisymm ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h.le)
    ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h.ge)

end FixedMass
