import FixedMass.PhysicalNonlinearTestPairing
import FixedMass.PhysicalCoarseHeatTensorLimit

/-! The mixed-time functional used by the nonlinear telescope is the
same rescaled kernel pairing used by the coarse linear MGF. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal FixedMass InnerProductSpace

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000 in
theorem unitCoarseResidualHeatTest_dilatedHeatProfile
    {r d σ : ℝ} [Fact (0 < (1 : ℝ)/r)] (hr : 0 < r) (hd : 0 ≤ d) (hσ : 0 < σ)
    (f : Coordinates 4 → ℝ) (hf : Measurable f) (hfi : Integrable f) :
    unitCoarseResidualHeatTest (r^2*d) (unitCoarseDilatedHeatProfile (r := r) hσ f hf hfi) =
      unitCoarseDilatedHeatProfile (r := r) (add_pos_of_nonneg_of_pos hd hσ) f hf hfi := by
  by_cases h : d = 0
  · subst d
    simp only [mul_zero,unitCoarseResidualHeatTest,dif_neg (lt_irrefl _),zero_add]
  · have hd₀ := lt_of_le_of_ne hd (Ne.symm h)
    rw [unitCoarseResidualHeatTest,dif_pos (mul_pos (sq_pos_of_pos hr) hd₀)]
    unfold unitCoarseDilatedHeatProfile
    rw [coarseRealHeatConvolution_unit_dilation hr hd₀,coarseRealHeatConvolution_periodicProfile hd₀]

set_option maxHeartbeats 1300000 in
theorem physicalFullKernelCellPairing_dilatedHeatTensor_eq_mixedFunctional
    {Ω I : Type*} [Fintype I] {r Δ : ℝ} [Fact (0 < (1 : ℝ)/r)]
    (hr : 0 < r) (hΔ : 0 < Δ) (V : Ω → UnitTorusOperator)
    (a : I → ℝ) (f k : I → Coordinates 4 → ℝ)
    (hf : ∀ i, Measurable (f i)) (hk : ∀ i, Measurable (k i))
    (hfi : ∀ i, Integrable (f i)) (hki : ∀ i, Integrable (k i))
    (σ τ d e s t : I → ℝ)
    (hσ : ∀ i, 0 < σ i) (hτ : ∀ i, 0 < τ i) (hd : ∀ i, 0 ≤ d i) (he : ∀ i, 0 ≤ e i)
    (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i)
    (hS : ∀ i, d i+σ i = Δ+s i) (hT : ∀ i, e i+τ i = Δ+t i) (p : Ω) :
    let F (i : I) := unitCoarseDilatedHeatProfile (r := r) (hσ i) (f i) (hf i) (hfi i)
    let K (i : I) := unitCoarseDilatedHeatProfile (r := r) (hτ i) (k i) (hk i) (hki i)
    physicalFullKernelCellPairing (mul_pos (sq_pos_of_pos hr) hΔ) V
      (physicalCoarseDilatedHeatTensorTest (r := r) a f k hf hk hfi hki hs ht) univ p =
      physicalMixedHeatTensorFunctional (fun i ↦ r⁻¹^2*a i) F K (fun i ↦ r^2*d i) (fun i ↦ r^2*e i)
        (fun i ↦ mul_nonneg (sq_nonneg r) (hd i)) (fun i ↦ mul_nonneg (sq_nonneg r) (he i)) (V p) := by
  intro F K
  rw [physicalFullKernelCellPairing_dilatedHeatTensor_eq_operator hr hΔ V a f k hf hk hfi hki hs ht p,
    physicalMixedHeatTensorFunctional_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [← unitCoarseTestL2_residualHeatTest (mul_nonneg (sq_nonneg r) (hd i)) (F i),
    ← unitCoarseTestL2_residualHeatTest (mul_nonneg (sq_nonneg r) (he i)) (K i)]
  dsimp only [F,K]
  rw [unitCoarseResidualHeatTest_dilatedHeatProfile hr (hd i) (hσ i) (f i) (hf i) (hfi i),
    unitCoarseResidualHeatTest_dilatedHeatProfile hr (he i) (hτ i) (k i) (hk i) (hki i)]
  have hF := congrArg (fun u : {v : ℝ // 0 < v} ↦
    unitCoarseDilatedHeatProfile (r := r) u.property (f i) (hf i) (hfi i))
    (Subtype.ext (hS i) :
      (⟨d i+σ i,add_pos_of_nonneg_of_pos (hd i) (hσ i)⟩ : {v : ℝ // 0 < v}) =
        ⟨Δ+s i,add_pos hΔ (hs i)⟩)
  have hK := congrArg (fun u : {v : ℝ // 0 < v} ↦
    unitCoarseDilatedHeatProfile (r := r) u.property (k i) (hk i) (hki i))
    (Subtype.ext (hT i) :
      (⟨e i+τ i,add_pos_of_nonneg_of_pos (he i) (hτ i)⟩ : {v : ℝ // 0 < v}) =
        ⟨Δ+t i,add_pos hΔ (ht i)⟩)
  simp only at hF hK
  rw [hF,hK]

end FixedMass
