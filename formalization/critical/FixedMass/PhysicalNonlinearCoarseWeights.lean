import FixedMass.PhysicalNonlinearCoarseBridge

/-! The exact compensated Euclidean heat tests satisfy the full
physical spatial envelope used by the geometric remainder. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal NNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000 in
theorem physicalResidualTensorTest_dilatedHeatProfile_eq
    {I : Type*} [Fintype I] {r θ : ℝ} [Fact (0 < (1 : ℝ)/r)] (hr : 0 < r)
    (a : I → ℝ) (f k : I → Coordinates 4 → ℝ)
    (hf : ∀ i, Measurable (f i)) (hk : ∀ i, Measurable (k i))
    (hfi : ∀ i, Integrable (f i)) (hki : ∀ i, Integrable (k i))
    (σ τ s t : I → ℝ) (hσ : ∀ i, 0 < σ i) (hτ : ∀ i, 0 < τ i)
    (hs : ∀ i, θ ≤ s i) (ht : ∀ i, θ ≤ t i) :
    let F (i : I) := unitCoarseDilatedHeatProfile (r := r) (hσ i) (f i) (hf i) (hfi i)
    let K (i : I) := unitCoarseDilatedHeatProfile (r := r) (hτ i) (k i) (hk i) (hki i)
    let d (i : I) := (s i-θ)/r^2
    let e (i : I) := (t i-θ)/r^2
    physicalResidualTensorTest (fun i ↦ r⁻¹^2*a i) F K s t θ =
      physicalCoarseDilatedHeatTensorTest (r := r) a f k hf hk hfi hki
        (fun i ↦ add_pos_of_nonneg_of_pos (div_nonneg (sub_nonneg.mpr (hs i)) (sq_nonneg r)) (hσ i))
        (fun i ↦ add_pos_of_nonneg_of_pos (div_nonneg (sub_nonneg.mpr (ht i)) (sq_nonneg r)) (hτ i)) := by
  intro F K d e
  have hD (i : I) : s i-θ = r^2*d i := by
    dsimp only [d]
    field_simp [hr.ne']
  have hE (i : I) : t i-θ = r^2*e i := by
    dsimp only [e]
    field_simp [hr.ne']
  have hF (i : I) := unitCoarseResidualHeatTest_dilatedHeatProfile hr
    (div_nonneg (sub_nonneg.mpr (hs i)) (sq_nonneg r)) (hσ i) (f i) (hf i) (hfi i)
  have hK (i : I) := unitCoarseResidualHeatTest_dilatedHeatProfile hr
    (div_nonneg (sub_nonneg.mpr (ht i)) (sq_nonneg r)) (hτ i) (k i) (hk i) (hki i)
  unfold physicalResidualTensorTest physicalCoarseDilatedHeatTensorTest
  congr 1
  · funext i
    rw [hD i]
    exact hF i
  · funext i
    rw [hE i]
    exact hK i

set_option maxHeartbeats 1600000 in
theorem exists_physicalResidualTensorTest_dilatedHeatProfile_bound
    {I : Type*} [Fintype I] {τ₀ T R : ℝ} (hτ₀ : 0 < τ₀) (hT : 0 < T) (hR : 0 ≤ R)
    (a : I → ℝ) (f k : I → Coordinates 4 → ℝ)
    (hf : ∀ i, Measurable (f i)) (hk : ∀ i, Measurable (k i))
    (hfi : ∀ i, Integrable (f i)) (hki : ∀ i, Integrable (k i))
    (hSuppF : ∀ i y, R < ‖y‖ → f i y = 0) (hSuppK : ∀ i y, R < ‖y‖ → k i y = 0)
    (F K : I → ℝ≥0) (hF : ∀ i, LipschitzWith (F i) (f i)) (hK : ∀ i, LipschitzWith (K i) (k i)) :
    ∃ B : ℝ, 0 < B ∧ ∀ {r θ : ℝ} [Fact (0 < (1 : ℝ)/r)], 0 < r → 2*Real.sqrt T ≤ 1/r →
      ∀ (σ τ s t : I → ℝ) (hσ : ∀ i, 0 < σ i) (hτ : ∀ i, 0 < τ i),
      (∀ i, θ ≤ s i) → (∀ i, θ ≤ t i) →
      (∀ i, (s i-θ)/r^2+σ i ∈ Icc τ₀ T) → (∀ i, (t i-θ)/r^2+τ i ∈ Icc τ₀ T) →
      let f' (i : I) := unitCoarseDilatedHeatProfile (r := r) (hσ i) (f i) (hf i) (hfi i)
      let k' (i : I) := unitCoarseDilatedHeatProfile (r := r) (hτ i) (k i) (hk i) (hki i)
      ∀ x y, ‖physicalResidualTensorTest (fun i ↦ r⁻¹^2*a i) f' k' s t θ (x,y)‖ ≤
        (B/r^2)*coarsePolynomialWeight r x := by
  obtain ⟨B,hB,hTest⟩ := exists_physicalCoarseDilatedHeatTensorTest_bounds hτ₀ hT hR a f k hf hk hfi hki
    hSuppF hSuppK F K hF hK
  refine ⟨B+1,by positivity,?_⟩
  intro r θ _ hr hPeriod σ τ s t hσ hτ hs ht hsWindow htWindow f' k' x y
  have hEq := physicalResidualTensorTest_dilatedHeatProfile_eq hr a f k hf hk hfi hki σ τ s t hσ hτ hs ht
  rw [hEq]
  exact ((hTest hr hPeriod hsWindow htWindow).1 x y).trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg r))
      (coarsePolynomialWeight_nonneg x))

end FixedMass
