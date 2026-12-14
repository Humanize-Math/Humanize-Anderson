import FixedMass.PhysicalRareIndexedLinearProfiles
import FixedMass.PhysicalRareTestTimes

/-! A compact probe with a vanishing factor gives zero in both linear
readouts and in the nonlinear mixed tensor. -/

open Function MeasureTheory PAM4D Set
open scoped ENNReal InnerProductSpace FixedMass

noncomputable section
namespace FixedMass

theorem rarePhysicalOuterTestDefault_eq_zero (L : ℝ) [Fact (0 < L)]
    (f : C(Coordinates 4, ℝ)) (hf : HasCompactSupport (f : Coordinates 4 → ℝ)) (h : f = 0) :
    rarePhysicalOuterTestDefault L f hf = 0 := by
  subst f
  classical
  by_cases h : tsupport ((0 : C(Coordinates 4, ℝ)) : Coordinates 4 → ℝ) ⊆ rareCenteredOpenCell L
  · rw [rarePhysicalOuterTestDefault_eq _ _ h]
    ext x
    have hB := rarePhysicalOuterTest_weighted_bound L (0 : C(Coordinates 4, ℝ)).continuous hf h
      (A := 0) (fun _ ↦ by simp) x
    have hB' : |rarePhysicalOuterTest L (0 : C(Coordinates 4, ℝ)).continuous hf h x| ≤ 0 := by
      simpa only [zero_div,zero_mul] using hB
    exact abs_eq_zero.1 (le_antisymm hB' (abs_nonneg _))
  · simp only [rarePhysicalOuterTestDefault,dif_neg h]

theorem unitCoarseDilatedHeatProfile_eq_zero {r t : ℝ} [Fact (0 < 1/r)] (ht : 0 < t)
    (f : C(Coordinates 4, ℝ)) (hf : HasCompactSupport (f : Coordinates 4 → ℝ)) (h : f = 0) :
    unitCoarseDilatedHeatProfile (r := r) ht f f.continuous.measurable
      (f.continuous.integrable_of_hasCompactSupport hf) = 0 := by
  subst f
  ext x
  simp [unitCoarseDilatedHeatProfile,unitCoarseDilatedTest,coarsePeriodicHeatProfileContinuous,coarsePeriodicHeatProfile]

private theorem rare_unitCoarseTestL2_zero : unitCoarseTestL2 (0 : C(UnitTorus, ℝ)) = 0 := by
  apply Lp.ext
  filter_upwards [unitCoarseTestL2_ae_coe (0 : C(UnitTorus, ℝ)),Lp.coeFn_zero ℂ 2 (volume : Measure UnitTorus)]
    with x hx h0
  rw [hx,h0]
  rfl

theorem physicalRareMixed_unit_tensor_eq_zero_of_factor
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (f k : C(UnitTorus, ℝ)) (V : UnitTorusOperator)
    (h : f=0 ∨ k=0) :
    physicalMixedHeatTensorFunctional (fun _ : Unit ↦ 1) (fun _ ↦ f) (fun _ ↦ k)
      (fun _ ↦ s) (fun _ ↦ t) (fun _ ↦ hs) (fun _ ↦ ht) V = 0 := by
  rw [physicalMixedHeatTensorFunctional_apply,Fintype.sum_unique,one_mul]
  rcases h with hf|hk
  · simp only [hf,rare_unitCoarseTestL2_zero,map_zero,inner_zero_left,Complex.zero_re]
  · simp only [hk,rare_unitCoarseTestL2_zero,map_zero,inner_zero_right,Complex.zero_re]

theorem physicalRareScreenedTensorPair_eq_zero_of_factor
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (f k : C(UnitTorus, ℝ)) (V : UnitTorusOperator)
    (h : f=0 ∨ k=0) : physicalRareScreenedTensorPair s t hs ht f k V = 0 := by
  unfold physicalRareScreenedTensorPair
  rcases h with hf|hk
  · simp only [hf,rare_unitCoarseTestL2_zero,map_zero,inner_zero_left,Complex.zero_re]
  · simp only [hk,rare_unitCoarseTestL2_zero,map_zero,inner_zero_right,Complex.zero_re]

theorem microscopicGaussianPairing_zero_test
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (ε g : ℝ) (p : Ω) : microscopicGaussianPairing φ W ε g 0 p = 0 := by
  simp [microscopicGaussianPairing]

theorem rareWeightedProbe_factor_zero_of_product_zero (f k : C(Coordinates 4, ℝ))
    (hf : HasCompactSupport (f : Coordinates 4 → ℝ)) (hk : HasCompactSupport (k : Coordinates 4 → ℝ))
    (h : rareWeightedProbeNorm f*rareWeightedProbeNorm k = 0) : f=0 ∨ k=0 :=
  (mul_eq_zero.mp h).imp (eq_zero_of_rareWeightedProbeNorm_eq_zero f hf)
    (eq_zero_of_rareWeightedProbeNorm_eq_zero k hk)

end FixedMass
