import FixedMass.RarePhysicalLinearTensor
import FixedMass.PhysicalRareScreenedTestSum
import FixedMass.PhysicalRareLinearTestSum

/-! The two possible linear starting fields agree with their exact test
statistics on the configuration used by the nonlinear telescope. -/

open Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal InnerProductSpace FixedMass ComplexConjugate

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2100000 in
theorem physicalMixedHeatTensor_single_eq_rareScreenedPair {r s t : ℝ}
    [Fact (0 < (1:ℝ)/r)] (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    {f k : Coordinates 4 → ℝ} (hf : Continuous f) (hk : Continuous k)
    (hfc : HasCompactSupport f) (hkc : HasCompactSupport k)
    (hFs : tsupport f ⊆ rareCenteredOpenCell (1/r)) (hKs : tsupport k ⊆ rareCenteredOpenCell (1/r))
    (V : UnitTorusOperator) :
    let F (_ : Unit) := rarePhysicalOuterTest (1/r) hf hfc hFs
    let K (_ : Unit) := rarePhysicalOuterTest (1/r) hk hkc hKs
    let f₀ := unitCoarseDilatedHeatProfile (r := r) hs f hf.measurable (hf.integrable_of_hasCompactSupport hfc)
    let k₀ := unitCoarseDilatedHeatProfile (r := r) ht k hk.measurable (hk.integrable_of_hasCompactSupport hkc)
    physicalMixedHeatTensorFunctional (fun _ : Unit ↦ 1) F K (fun _ ↦ r^2*s) (fun _ ↦ r^2*t)
      (fun _ ↦ (mul_pos (sq_pos_of_pos hr) hs).le) (fun _ ↦ (mul_pos (sq_pos_of_pos hr) ht).le) V =
        r⁻¹^2*physicalRareScreenedTensorPair 0 0 le_rfl le_rfl f₀ k₀ V := by
  intro F K f₀ k₀
  unfold physicalRareScreenedTensorPair
  rw [physicalMixedHeatTensorFunctional_apply]
  simp only [Fintype.sum_unique,one_mul]
  have hZero (g : C(UnitTorus, ℝ)) :
      torusFourierHeat 0 le_rfl (unitCoarseTestL2 g) = unitCoarseTestL2 g := by
    rw [← unitCoarseTestL2_residualHeatTest]
    simp [unitCoarseResidualHeatTest]
  rw [hZero,hZero,← unitCoarseTestL2_residualHeatTest,← unitCoarseTestL2_residualHeatTest]
  dsimp only [F,K]
  rw [unitCoarseResidualHeatTest_rarePhysicalOuterTest hr hs hf hfc hFs,
    unitCoarseResidualHeatTest_rarePhysicalOuterTest hr ht hk hkc hKs,
    unitCoarseTestL2_smul_real,unitCoarseTestL2_smul_real,map_smul,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal,← mul_assoc,← Complex.ofReal_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  dsimp only [f₀,k₀]
  rw [one_div]
  ring

theorem centered_physicalMixedHeatTensor_single_eq_rareScreenedPair
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {r s t : ℝ} [Fact (0 < (1:ℝ)/r)] (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    {f k : Coordinates 4 → ℝ} (hf : Continuous f) (hk : Continuous k)
    (hfc : HasCompactSupport f) (hkc : HasCompactSupport k)
    (hFs : tsupport f ⊆ rareCenteredOpenCell (1/r)) (hKs : tsupport k ⊆ rareCenteredOpenCell (1/r))
    (V : Ω → UnitTorusOperator) (p : Ω) :
    let F (_ : Unit) := rarePhysicalOuterTest (1/r) hf hfc hFs
    let K (_ : Unit) := rarePhysicalOuterTest (1/r) hk hkc hKs
    let f₀ := unitCoarseDilatedHeatProfile (r := r) hs f hf.measurable (hf.integrable_of_hasCompactSupport hfc)
    let k₀ := unitCoarseDilatedHeatProfile (r := r) ht k hk.measurable (hk.integrable_of_hasCompactSupport hkc)
    let S := physicalMixedHeatTensorFunctional (fun _ : Unit ↦ 1) F K (fun _ ↦ r^2*s) (fun _ ↦ r^2*t)
      (fun _ ↦ (mul_pos (sq_pos_of_pos hr) hs).le) (fun _ ↦ (mul_pos (sq_pos_of_pos hr) ht).le)
    centeredKernelStatistic μ (S ∘ V) p =
      r⁻¹^2*centeredKernelStatistic μ (physicalRareScreenedTensorPair 0 0 le_rfl le_rfl f₀ k₀ ∘ V) p := by
  intro F K f₀ k₀ S
  have hEq : S ∘ V = fun q ↦ r⁻¹^2*physicalRareScreenedTensorPair 0 0 le_rfl le_rfl f₀ k₀ (V q) :=
    funext fun q ↦ physicalMixedHeatTensor_single_eq_rareScreenedPair hr hs ht hf hk hfc hkc hFs hKs (V q)
  rw [hEq,centeredKernelStatistic,integral_const_mul,centeredKernelStatistic,mul_sub]
  rfl

theorem physicalRareRaw_unit_diagonal_eq
    {r s t : ℝ} [Fact (0 < (1:ℝ)/r)] (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    {f k : Coordinates 4 → ℝ} (hf : Continuous f) (hk : Continuous k)
    (hfc : HasCompactSupport f) (hkc : HasCompactSupport k)
    (hFs : tsupport f ⊆ rareCenteredOpenCell (1/r)) (hKs : tsupport k ⊆ rareCenteredOpenCell (1/r)) :
    let F := rarePhysicalOuterTest (1/r) hf hfc hFs
    let K := rarePhysicalOuterTest (1/r) hk hkc hKs
    let f₀ := unitCoarseDilatedHeatProfile (r := r) hs f hf.measurable (hf.integrable_of_hasCompactSupport hfc)
    let k₀ := unitCoarseDilatedHeatProfile (r := r) ht k hk.measurable (hk.integrable_of_hasCompactSupport hkc)
    diagonalTensorTest (fun _ : Unit ↦ 1) (fun _ ↦ unitCoarseResidualHeatTest (r^2*s) F)
      (fun _ ↦ unitCoarseResidualHeatTest (r^2*t) K) = r⁻¹^2 • (f₀*k₀) := by
  intro F K f₀ k₀
  have h := diagonalTensorTest_rarePhysicalOuter_eq_coarse hr (fun _ : Unit ↦ 1)
    (fun _ ↦ f) (fun _ ↦ k) (fun _ ↦ hf) (fun _ ↦ hk) (fun _ ↦ hfc) (fun _ ↦ hkc)
    (fun _ ↦ hFs) (fun _ ↦ hKs) (fun _ ↦ s) (fun _ ↦ t) (fun _ ↦ hs) (fun _ ↦ ht)
  rw [h]
  ext x
  simp only [diagonalTensorTest_apply,physicalCoarseTensorTest,Fintype.sum_unique,mul_one,
    ContinuousMap.coe_mk,ContinuousMap.smul_apply,ContinuousMap.mul_apply,smul_eq_mul,f₀,k₀]
  ring

end FixedMass
