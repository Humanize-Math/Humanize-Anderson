import FixedMass.RareMarkedGramPhysicalProbe
import FixedMass.RarePhysicalOuterPairing
import FixedMass.RarePhysicalTensorNormalization

/-! The centered marked test uses two L² chart tests. Its physical
residual weight has order four in the inverse observation radius. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass InnerProductSpace ComplexConjugate

noncomputable section
namespace FixedMass
namespace RareRayleighScales

local instance rareMarkedPhysicalTensorUnitFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

theorem markedUnitProbe_eq_chartTest (d : RareRayleighScales) (n : ℕ)
    {f : Coordinates 4 → ℝ} (hf : Continuous f) (hFc : HasCompactSupport f)
    (hFs : tsupport f ⊆ rareCenteredOpenCell (d.L n)) (u : EuclideanRealL2) (hu : ⇑u =ᵐ[volume] f) :
    d.markedUnitProbe n u = (d.L n : ℂ) • unitCoarseTestL2
      (@rarePhysicalOuterTest (d.L n) (d.hL₀ n) f hf hFc hFs) := by
  letI : Fact (0 < d.L n) := d.hL₀ n
  change (rareTorusRescaling (d.L n)).symm (rareCenteredComplexRestriction (d.L n) u) = _
  rw [rareCenteredComplexRestriction_eq_rarePhysicalOuterTest (d.L n) hf hFc hFs u hu,
    LinearIsometryEquiv.symm_apply_apply]

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 3500 in
theorem marked_probe_pair_eq_physical_tensor (d : RareRayleighScales)
    (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (J : UnitTorusOperator)
    {f k : Coordinates 4 → ℝ} (hf : Continuous f) (hk : Continuous k)
    (hFc : HasCompactSupport f) (hKc : HasCompactSupport k)
    (hFs : tsupport f ⊆ rareCenteredOpenCell (d.L n)) (hKs : tsupport k ⊆ rareCenteredOpenCell (d.L n))
    (u v : EuclideanRealL2) (hu : ⇑u =ᵐ[volume] f) (hv : ⇑v =ᵐ[volume] k) :
    let F (_ : Unit) := @rarePhysicalOuterTest (d.L n) (d.hL₀ n) f hf hFc hFs
    let K (_ : Unit) := @rarePhysicalOuterTest (d.L n) (d.hL₀ n) k hk hKc hKs
    let S := torusFourierHeat (L := 1) t ht
    (kernelPair J (S (d.markedUnitProbe n u)) (S (d.markedUnitProbe n v))).re =
      physicalMixedHeatTensorFunctional (fun _ : Unit => (d.L n)^2) F K
        (fun _ => t) (fun _ => t) (fun _ => ht) (fun _ => ht) J := by
  intro F K S
  rw [d.markedUnitProbe_eq_chartTest n hf hFc hFs u hu,
    d.markedUnitProbe_eq_chartTest n hk hKc hKs v hv]
  simp only [kernelPair,map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
    physicalMixedHeatTensorFunctional_apply,Fintype.sum_unique,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]
  change (d.L n)*((d.L n)*(⟪S (unitCoarseTestL2 (F ())),J (S (unitCoarseTestL2 (K ())))⟫_ℂ).re) =
    (d.L n)^2*(⟪S (unitCoarseTestL2 (F ())),J (S (unitCoarseTestL2 (K ())))⟫_ℂ).re
  ring

end RareRayleighScales

theorem exists_rarePhysicalMarkedResidual_bound {D : ℝ} (hD : 0 ≤ D) :
    ∃ B ≥ 1, ∀ (L : ℝ) [Fact (0 < L)] {f k : Coordinates 4 → ℝ}
      (hf : Continuous f) (hk : Continuous k) (hFc : HasCompactSupport f) (hKc : HasCompactSupport k)
      (hFs : tsupport f ⊆ rareCenteredOpenCell L) (hKs : tsupport k ⊆ rareCenteredOpenCell L)
      {A E s t v : ℝ} (hA : 0 ≤ A) (hE : 0 ≤ E)
      (hF : ∀ x, (1+‖x‖)^12*‖f x‖ ≤ A) (hK : ∀ x, (1+‖x‖)^12*‖k x‖ ≤ E)
      (hs : s-v ∈ Icc 0 (D*(L⁻¹)^2)) (ht : t-v ∈ Icc 0 (D*(L⁻¹)^2))
      (x y : UnitTorus),
      ‖physicalResidualTensorTest (fun _ : Unit => L^2)
        (fun _ => rarePhysicalOuterTest L hf hFc hFs) (fun _ => rarePhysicalOuterTest L hk hKc hKs)
        (fun _ => s) (fun _ => t) v (x,y)‖ ≤
        (B*A*E/(L⁻¹)^4)*coarsePolynomialWeight L⁻¹ x := by
  obtain ⟨B,hB,hRes⟩ := exists_rarePhysicalOuterResidual_bound hD
  refine ⟨B,hB,?_⟩
  intro L _ f k hf hk hFc hKc hFs hKs A E s t v hA hE hF hK hs ht x y
  have hL : 0 < L := Fact.out
  have h := hRes L hf hk hFc hKc hFs hKs hA hE hF hK hs ht x y
  rw [physicalResidualTensorTest_single_smul,ContinuousMap.smul_apply,norm_smul,
    Real.norm_of_nonneg (sq_nonneg L)]
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg L)).trans_eq ?_
  field_simp [hL.ne'] <;> ring

end FixedMass
