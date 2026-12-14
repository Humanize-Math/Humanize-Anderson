import FixedMass.PhysicalRareTensorEndpoints
import FixedMass.RarePhysicalTensorNormalization
import FixedMass.PhysicalSmallThresholdPointIdentities

/-! Read the normalized starting tests with their actual Gaussian or
screened statistics on the whole candidate product. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem physicalRareRaw_single_start_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (ε g a : ℝ) {r s t : ℝ} [Fact (0 < (1:ℝ)/r)] (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    {f k : Coordinates 4 → ℝ} (hf : Continuous f) (hk : Continuous k)
    (hfc : HasCompactSupport f) (hkc : HasCompactSupport k)
    (hFs : tsupport f ⊆ rareCenteredOpenCell (1/r)) (hKs : tsupport k ⊆ rareCenteredOpenCell (1/r))
    (p : Ω) :
    let F := rarePhysicalOuterTest (1/r) hf hfc hFs
    let K := rarePhysicalOuterTest (1/r) hk hkc hKs
    let f₀ := unitCoarseDilatedHeatProfile (r := r) hs f hf.measurable (hf.integrable_of_hasCompactSupport hfc)
    let k₀ := unitCoarseDilatedHeatProfile (r := r) ht k hk.measurable (hk.integrable_of_hasCompactSupport hkc)
    let ψ := diagonalTensorTest (fun _ : Unit ↦ a)
      (fun _ ↦ unitCoarseResidualHeatTest (r^2*s) F) (fun _ ↦ unitCoarseResidualHeatTest (r^2*t) K)
    microscopicGaussianPairing φ W ε g ψ p =
      a*microscopicGaussianPairing φ W ε g ((r⁻¹^2) • (f₀*k₀)) p := by
  intro F K f₀ k₀ ψ
  let u := unitCoarseResidualHeatTest (r^2*s) F
  let v := unitCoarseResidualHeatTest (r^2*t) K
  have hψ : ψ = a • (u*v) := by
    ext x
    simp [ψ,u,v,diagonalTensorTest_apply,physicalCoarseTensorTest,mul_assoc]
  have hUnit : diagonalTensorTest (fun _ : Unit ↦ 1) (fun _ ↦ u) (fun _ ↦ v) = u*v := by
    ext x
    simp [diagonalTensorTest_apply,physicalCoarseTensorTest]
  have h := physicalRareRaw_unit_diagonal_eq hr hs ht hf hk hfc hkc hFs hKs
  change diagonalTensorTest (fun _ : Unit ↦ 1) (fun _ ↦ u) (fun _ ↦ v) = _ at h
  rw [hUnit] at h
  rw [hψ,h]
  unfold microscopicGaussianPairing
  simp only [ContinuousMap.smul_apply,smul_eq_mul,mul_assoc,integral_const_mul]
  ring

theorem physicalRareScreened_single_start_eq
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {r s t : ℝ} [Fact (0 < (1:ℝ)/r)] (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) (a : ℝ)
    {f k : Coordinates 4 → ℝ} (hf : Continuous f) (hk : Continuous k)
    (hfc : HasCompactSupport f) (hkc : HasCompactSupport k)
    (hFs : tsupport f ⊆ rareCenteredOpenCell (1/r)) (hKs : tsupport k ⊆ rareCenteredOpenCell (1/r))
    (V : Ω → UnitTorusOperator) (p : Ω) :
    let F (_ : Unit) := rarePhysicalOuterTest (1/r) hf hfc hFs
    let K (_ : Unit) := rarePhysicalOuterTest (1/r) hk hkc hKs
    let f₀ := unitCoarseDilatedHeatProfile (r := r) hs f hf.measurable (hf.integrable_of_hasCompactSupport hfc)
    let k₀ := unitCoarseDilatedHeatProfile (r := r) ht k hk.measurable (hk.integrable_of_hasCompactSupport hkc)
    let S := physicalMixedHeatTensorFunctional (fun _ : Unit ↦ a) F K (fun _ ↦ r^2*s) (fun _ ↦ r^2*t)
      (fun _ ↦ (mul_pos (sq_pos_of_pos hr) hs).le) (fun _ ↦ (mul_pos (sq_pos_of_pos hr) ht).le)
    centeredKernelStatistic μ (S ∘ V) p =
      a*(r⁻¹^2*centeredKernelStatistic μ (physicalRareScreenedTensorPair 0 0 le_rfl le_rfl f₀ k₀ ∘ V) p) := by
  intro F K f₀ k₀ S
  let hS := (mul_pos (sq_pos_of_pos hr) hs).le
  let hT := (mul_pos (sq_pos_of_pos hr) ht).le
  let S₀ := physicalMixedHeatTensorFunctional (fun _ : Unit ↦ 1) F K (fun _ ↦ r^2*s) (fun _ ↦ r^2*t)
    (fun _ ↦ hS) (fun _ ↦ hT)
  have hEq : S ∘ V = fun q ↦ a*(S₀ ∘ V) q := by
    funext q
    exact physicalMixedHeatTensorFunctional_single_smul a hS hT (F ()) (K ()) (V q)
  have hCenter : centeredKernelStatistic μ (S ∘ V) p = a*centeredKernelStatistic μ (S₀ ∘ V) p := by
    rw [hEq,centeredKernelStatistic,integral_const_mul,centeredKernelStatistic,mul_sub]
  rw [hCenter]
  exact congrArg (a*·) (centered_physicalMixedHeatTensor_single_eq_rareScreenedPair
    μ hr hs ht hf hk hfc hkc hFs hKs V p)

end FixedMass
