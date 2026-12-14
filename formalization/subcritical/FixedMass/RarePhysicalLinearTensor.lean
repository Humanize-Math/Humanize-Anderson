import FixedMass.RarePhysicalOuterHeat

/-! The screened and Gaussian linear tests use exactly the same outer
heat times as the nonlinear product test on the retained sample. -/

open Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal InnerProductSpace FixedMass ComplexConjugate

noncomputable section
namespace FixedMass

local instance rarePhysicalLinearTensorUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem unitCoarseTestL2_smul_real (c : ℝ) (f : C(UnitTorus, ℝ)) :
    unitCoarseTestL2 (c • f) = (c:ℂ) • unitCoarseTestL2 f := by
  apply Lp.ext
  filter_upwards [unitCoarseTestL2_ae_coe (c • f),unitCoarseTestL2_ae_coe f,
    Lp.coeFn_smul (c:ℂ) (unitCoarseTestL2 f)] with x h₁ h₂ h₃
  rw [h₁,h₃,Pi.smul_apply,h₂]
  change ((c*f x : ℝ):ℂ) = (c:ℂ)*(f x:ℂ)
  exact Complex.ofReal_mul _ _

set_option maxHeartbeats 1900000 in
theorem physicalFullKernelCellPairing_eq_rarePhysicalOuterTensor
    {Ω I : Type*} [Fintype I] {r Δ : ℝ} [Fact (0 < (1:ℝ)/r)]
    (hr : 0 < r) (hΔ : 0 < Δ) (V : Ω → UnitTorusOperator) (a : I → ℝ)
    (f k : I → Coordinates 4 → ℝ) (hf : ∀ i, Continuous (f i)) (hk : ∀ i, Continuous (k i))
    (hFc : ∀ i, HasCompactSupport (f i)) (hKc : ∀ i, HasCompactSupport (k i))
    (hFs : ∀ i, tsupport (f i) ⊆ rareCenteredOpenCell (1/r))
    (hKs : ∀ i, tsupport (k i) ⊆ rareCenteredOpenCell (1/r))
    (s t : I → ℝ) (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i) (p : Ω) :
    let F (i : I) := rarePhysicalOuterTest (1/r) (hf i) (hFc i) (hFs i)
    let K (i : I) := rarePhysicalOuterTest (1/r) (hk i) (hKc i) (hKs i)
    let S (i : I) := r^2*(Δ+s i)
    let T (i : I) := r^2*(Δ+t i)
    physicalFullKernelCellPairing (mul_pos (sq_pos_of_pos hr) hΔ) V
      (physicalCoarseDilatedHeatTensorTest (r := r) a f k (fun i ↦ (hf i).measurable)
        (fun i ↦ (hk i).measurable) (fun i ↦ (hf i).integrable_of_hasCompactSupport (hFc i))
        (fun i ↦ (hk i).integrable_of_hasCompactSupport (hKc i)) hs ht) univ p =
      physicalMixedHeatTensorFunctional a F K S T
        (fun i ↦ mul_nonneg (sq_nonneg r) (add_nonneg hΔ.le (hs i).le))
        (fun i ↦ mul_nonneg (sq_nonneg r) (add_nonneg hΔ.le (ht i).le)) (V p) := by
  intro F K S T
  rw [physicalFullKernelCellPairing_dilatedHeatTensor_eq_operator hr hΔ V a f k _ _ _ _ hs ht p,
    physicalMixedHeatTensorFunctional_apply]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [F,K,S,T]
  rw [← unitCoarseTestL2_residualHeatTest,← unitCoarseTestL2_residualHeatTest,
    unitCoarseResidualHeatTest_rarePhysicalOuterTest hr (add_pos hΔ (hs i)) (hf i) (hFc i) (hFs i),
    unitCoarseResidualHeatTest_rarePhysicalOuterTest hr (add_pos hΔ (ht i)) (hk i) (hKc i) (hKs i),
    unitCoarseTestL2_smul_real,unitCoarseTestL2_smul_real,map_smul,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal,← mul_assoc,← Complex.ofReal_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rw [one_div]
  ring

theorem diagonalTensorTest_rarePhysicalOuter_eq_coarse {I : Type*} [Fintype I]
    {r : ℝ} [Fact (0 < (1:ℝ)/r)] (hr : 0 < r) (a : I → ℝ)
    (f k : I → Coordinates 4 → ℝ) (hf : ∀ i, Continuous (f i)) (hk : ∀ i, Continuous (k i))
    (hFc : ∀ i, HasCompactSupport (f i)) (hKc : ∀ i, HasCompactSupport (k i))
    (hFs : ∀ i, tsupport (f i) ⊆ rareCenteredOpenCell (1/r))
    (hKs : ∀ i, tsupport (k i) ⊆ rareCenteredOpenCell (1/r))
    (s t : I → ℝ) (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i) :
    diagonalTensorTest a
      (fun i ↦ unitCoarseResidualHeatTest (r^2*s i) (rarePhysicalOuterTest (1/r) (hf i) (hFc i) (hFs i)))
      (fun i ↦ unitCoarseResidualHeatTest (r^2*t i) (rarePhysicalOuterTest (1/r) (hk i) (hKc i) (hKs i))) =
      diagonalTensorTest (fun i ↦ r⁻¹^2*a i)
        (fun i ↦ unitCoarseDilatedHeatProfile (r := r) (hs i) (f i) (hf i).measurable
          ((hf i).integrable_of_hasCompactSupport (hFc i)))
        (fun i ↦ unitCoarseDilatedHeatProfile (r := r) (ht i) (k i) (hk i).measurable
          ((hk i).integrable_of_hasCompactSupport (hKc i))) := by
  ext x
  simp only [diagonalTensorTest_apply,physicalCoarseTensorTest,ContinuousMap.coe_mk]
  apply Finset.sum_congr rfl
  intro i _
  rw [unitCoarseResidualHeatTest_rarePhysicalOuterTest hr (hs i) (hf i) (hFc i) (hFs i),
    unitCoarseResidualHeatTest_rarePhysicalOuterTest hr (ht i) (hk i) (hKc i) (hKs i),
    ContinuousMap.smul_apply,ContinuousMap.smul_apply,smul_eq_mul,smul_eq_mul,one_div]
  ring

end FixedMass
