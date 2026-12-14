import FixedMass.RarePhysicalOuterTest
import FixedMass.RareCenteredPhysicalPairing
import FixedMass.PhysicalNonlinearTestPairing
import FixedMass.PhysicalHeatKernelForm

/-! Equality between the selected centered operator pairing and the
physical mixed tensor to which the nonlinear estimates apply. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal InnerProductSpace FixedMass ComplexConjugate Topology

noncomputable section
namespace FixedMass

local instance rarePhysicalOuterPairingUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000 in
theorem rareCenteredComplexRestriction_eq_rarePhysicalOuterTest (L : ℝ) [Fact (0 < L)]
    {f : Coordinates 4 → ℝ} (hf : Continuous f) (hFc : HasCompactSupport f)
    (hSupp : tsupport f ⊆ rareCenteredOpenCell L)
    (u : EuclideanRealL2) (hu : ⇑u =ᵐ[volume] f) :
    rareCenteredComplexRestriction L u =
      rareTorusRescaling L ((L : ℂ) • unitCoarseTestL2 (rarePhysicalOuterTest L hf hFc hSupp)) := by
  have hL : 0 < L := Fact.out
  let F := rarePhysicalOuterTest L hf hFc hSupp
  let D := rarePhysicalDilation L
  let p := unitCoarseTestL2 F
  let v : UnitTorusL2 := (L : ℂ) • p
  have hR := rareCenteredRepresentative_measurePreserving L
  have hRq : Measure.QuasiMeasurePreserving (rareCenteredRepresentative L)
      (volume : Measure (PAMTorus L)) (volume : Measure (Coordinates 4)) := by
    refine ⟨hR.measurable,?_⟩
    rw [hR.map_eq]
    exact Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  have hD := rareTorusDilation_measurePreserving L
  have hDq : Measure.QuasiMeasurePreserving (rareTorusDilation L) (volume : Measure (PAMTorus L)) volume := by
    refine ⟨hD.measurable,?_⟩
    rw [hD.map_eq]
    exact Measure.smul_absolutelyContinuous
  have hv : ⇑v =ᵐ[(volume : Measure UnitTorus)] fun x ↦ (L : ℂ)*(F x : ℂ) := by
    filter_upwards [Lp.coeFn_smul (L : ℂ) p,unitCoarseTestL2_ae_coe F] with x hx hpx
    rw [hx,Pi.smul_apply,hpx]
    rfl
  apply Lp.ext
  filter_upwards [rareCenteredComplexRestriction_coe L u, hRq.ae hu, rareTorusRescaling_coe L v, hDq.ae hv]
    with x hux hfx hJ hvx
  change u (rareCenteredRepresentative L x) = f (rareCenteredRepresentative L x) at hfx
  change v (rareTorusDilation L x) = (L : ℂ)*(F (rareTorusDilation L x) : ℂ) at hvx
  have hF : F (rareTorusDilation L x) = L*f (rareCenteredRepresentative L x) := by
    rw [← rarePhysicalDilation_apply]
    change (rarePhysicalOuterTest L hf hFc hSupp) (D x) = _
    change L*f (rareCenteredRepresentative L (D.symm (D x))) = _
    rw [D.symm_apply_apply]
  rw [hux,hfx,hJ,hvx,hF,Complex.ofReal_mul]
  have hLc : (L:ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  push_cast
  field_simp [hLc]
  <;> ring

set_option maxHeartbeats 1900000 in
theorem rareCentered_smoothedPotential_inner_eq_physicalTensor (L : ℝ) [Fact (0 < L)]
    {t : ℝ} (ht : 0 ≤ t) (V : UnitTorusOperator)
    (f k : Coordinates 4 → ℝ) (hf : Continuous f) (hk : Continuous k)
    (hFc : HasCompactSupport f) (hKc : HasCompactSupport k)
    (hFs : tsupport f ⊆ rareCenteredOpenCell L) (hKs : tsupport k ⊆ rareCenteredOpenCell L)
    (u v : EuclideanRealL2) (hu : ⇑u =ᵐ[volume] f) (hv : ⇑v =ᵐ[volume] k) :
    let S := torusFourierHeat t ht
    let F (_ : Unit) := rarePhysicalOuterTest L hf hFc hFs
    let K (_ : Unit) := rarePhysicalOuterTest L hk hKc hKs
    ⟪u,rareCenteredRealize ((((L^2 : ℝ)⁻¹ : ℂ)) • rareTransportOperator L (S*V*S)) v⟫_ℝ =
      physicalMixedHeatTensorFunctional (fun _ : Unit ↦ 1) F K (fun _ ↦ t) (fun _ ↦ t)
        (fun _ ↦ ht) (fun _ ↦ ht) V := by
  intro S F K
  let p := unitCoarseTestL2 (F ())
  let q := unitCoarseTestL2 (K ())
  have hF := rareCenteredComplexRestriction_eq_rarePhysicalOuterTest L hf hFc hFs u hu
  have hK := rareCenteredComplexRestriction_eq_rarePhysicalOuterTest L hk hKc hKs v hv
  change rareCenteredComplexRestriction L u = rareTorusRescaling L ((L : ℂ) • p) at hF
  change rareCenteredComplexRestriction L v = rareTorusRescaling L ((L : ℂ) • q) at hK
  rw [rareCenteredRealize_inner_eq_restriction,hF,hK,ContinuousLinearMap.smul_apply,
    rareTransportOperator_apply,inner_smul_right,(rareTorusRescaling L).inner_map_map,
    physicalMixedHeatTensorFunctional_apply,Fintype.sum_unique,one_mul]
  simp only [Complex.ofReal_pow]
  change ((((L : ℂ)^2)⁻¹)*⟪(L : ℂ) • p,(S*V*S) ((L : ℂ) • q)⟫_ℂ).re =
    (⟪S p,V (S q)⟫_ℂ).re
  rw [map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal]
  have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : 0 < L).ne'
  rw [show ((L : ℂ)^2)⁻¹*((L : ℂ)*((L : ℂ)*⟪p,(S*V*S) q⟫_ℂ)) =
      ⟪p,(S*V*S) q⟫_ℂ by field_simp [hLc]; ring]
  change (⟪p,S (V (S q))⟫_ℂ).re = _
  rw [← torusFourierHeat_inner_symmetric ht]

end FixedMass
