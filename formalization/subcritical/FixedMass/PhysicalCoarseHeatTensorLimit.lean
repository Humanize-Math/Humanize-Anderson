import FixedMass.PhysicalCoarseGaussianBranch
import FixedMass.PhysicalCoarseDilatedTensorBounds

/-! Fixed compact Euclidean tests, including their different endpoint
heat times, in the exact physical coarse formulas. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal FixedMass InnerProductSpace Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def physicalCoarseDilatedHeatTensorTest {I : Type*} [Fintype I] {r : ℝ} [Fact (0 < (1 : ℝ)/r)]
    (a : I → ℝ) (f k : I → Coordinates 4 → ℝ)
    (hf : ∀ j, Measurable (f j)) (hk : ∀ j, Measurable (k j))
    (hfi : ∀ j, Integrable (f j)) (hki : ∀ j, Integrable (k j))
    {s u : I → ℝ} (hs : ∀ j, 0 < s j) (hu : ∀ j, 0 < u j) : C(UnitTorus × UnitTorus, ℝ) :=
  physicalCoarseTensorTest (fun j ↦ r⁻¹^2*a j)
    (fun j ↦ unitCoarseDilatedHeatProfile (r := r) (hs j) (f j) (hf j) (hfi j))
    (fun j ↦ unitCoarseDilatedHeatProfile (r := r) (hu j) (k j) (hk j) (hki j))

set_option maxHeartbeats 1300000 in
theorem exists_physicalCoarseDilatedHeatTensorTest_bounds
    {I : Type*} [Fintype I] {τ T R : ℝ}
    (hτ : 0 < τ) (hT : 0 < T) (hR : 0 ≤ R)
    (a : I → ℝ) (f k : I → Coordinates 4 → ℝ)
    (hf : ∀ j, Measurable (f j)) (hk : ∀ j, Measurable (k j))
    (hfi : ∀ j, Integrable (f j)) (hki : ∀ j, Integrable (k j))
    (hSuppF : ∀ j y, R < ‖y‖ → f j y = 0) (hSuppK : ∀ j y, R < ‖y‖ → k j y = 0)
    (F K : I → ℝ≥0) (hF : ∀ j, LipschitzWith (F j) (f j)) (hK : ∀ j, LipschitzWith (K j) (k j)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {r : ℝ} [Fact (0 < (1 : ℝ)/r)], 0 < r → 2*Real.sqrt T ≤ 1/r →
      ∀ {s u : I → ℝ} (hs : ∀ j, s j ∈ Icc τ T) (hu : ∀ j, u j ∈ Icc τ T),
        let ψ := physicalCoarseDilatedHeatTensorTest (r := r) a f k hf hk hfi hki
          (fun j ↦ hτ.trans_le (hs j).1) (fun j ↦ hτ.trans_le (hu j).1)
        (∀ x y, ‖ψ (x,y)‖ ≤ (B/r^2)*coarsePolynomialWeight r x) ∧ ‖ψ‖ ≤ B/r^2 ∧
        ∀ ζ : Fin 3 → UnitTorus,
          (∫ x : UnitTorus, |anchoredCoarseCovarianceTest ψ univ x ζ - ψ (x,x)^2|) ≤
            (B/r)*uvVertexDiameter (Fin.cons 0 ζ) := by
  have hFB (j : I) := exists_unitCoarseDilatedHeatProfile_bounds hτ hT hR
    (f j) (hf j) (hfi j) (hSuppF j) (hF j)
  have hKB (j : I) := exists_unitCoarseDilatedHeatProfile_bounds hτ hT hR
    (k j) (hk j) (hki j) (hSuppK j) (hK j)
  choose bF cF hbF hF' using hFB
  choose bK cK hbK hK' using hKB
  let M (j : I) := ∫ x, ‖f j x‖
  have hM (j : I) : 0 ≤ M j := integral_nonneg fun x ↦ norm_nonneg (f j x)
  let A₀ := ∑ j, |a j| * bF j*bK j
  let A₁ := ∑ j, |a j| * M j*(cK j : ℝ)
  let A₂ := ∑ j, |a j| * M j*bK j
  let A₃ := ∑ j, |a j| * ((cF j : ℝ)*bK j+bF j*(cK j : ℝ))
  let C := max A₀ (A₀*A₁+A₃*A₂)
  have hA₀ : 0 ≤ A₀ := Finset.sum_nonneg fun j _ ↦ mul_nonneg (mul_nonneg (abs_nonneg _) (hbF j)) (hbK j)
  have hC : 0 ≤ C := hA₀.trans (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  intro r _ hr hPeriod s u hs hu ψ
  let f' (j : I) := unitCoarseDilatedHeatProfile (r := r) (hτ.trans_le (hs j).1) (f j) (hf j) (hfi j)
  let k' (j : I) := unitCoarseDilatedHeatProfile (r := r) (hτ.trans_le (hu j).1) (k j) (hk j) (hki j)
  have h := physicalCoarseTensorTest_dilated_bounds hr a bF bK M cF cK f' k' hbF hbK hM
    (fun j ↦ (hF' j hr hPeriod (hs j)).1)
    (fun j ↦ (hF' j hr hPeriod (hs j)).2.1)
    (fun j ↦ (hK' j hr hPeriod (hu j)).2.1)
    (fun j ↦ (hF' j hr hPeriod (hs j)).2.2.1)
    (fun j ↦ (hF' j hr hPeriod (hs j)).2.2.2)
    (fun j ↦ (hK' j hr hPeriod (hu j)).2.2.2)
  have hS : A₀/r^2 ≤ C/r^2 := div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  exact ⟨fun x y ↦ (h.1 x y).trans (mul_le_mul_of_nonneg_right hS (coarsePolynomialWeight_nonneg _)),
    h.2.1.trans hS,fun z ↦ (h.2.2.1 z).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (le_max_right _ _) hr.le) (uvVertexDiameter_nonneg _))⟩

set_option maxHeartbeats 1300000 in
theorem tendsto_physicalCoarseDilatedHeatTensorTest_diagonal_sq
    {ι I : Type*} {l : Filter ι} [l.IsCountablyGenerated] [Fintype I]
    (r : ι → ℝ) (hr : ∀ i, 0 < r i) (hPeriod : Tendsto (fun i ↦ 1/r i) l atTop)
    (a : I → ℝ) (f k : I → Coordinates 4 → ℝ)
    (hf : ∀ j, Measurable (f j)) (hk : ∀ j, Measurable (k j))
    (hfi : ∀ j, Integrable (f j)) (hki : ∀ j, Integrable (k j))
    (s u : I → ι → ℝ) (s₀ u₀ : I → ℝ) (hs : ∀ j i, 0 < s j i) (hu : ∀ j i, 0 < u j i)
    (hs₀ : ∀ j, 0 < s₀ j) (hu₀ : ∀ j, 0 < u₀ j)
    (hSLim : ∀ j, Tendsto (s j) l (𝓝 (s₀ j))) (hULim : ∀ j, Tendsto (u j) l (𝓝 (u₀ j)))
    {τ T R : ℝ} (hτ : 0 < τ) (hT : 0 < T) (hR : 0 ≤ R)
    (hWindow : ∀ᶠ i in l, ∀ j, s j i ∈ Icc τ T ∧ u j i ∈ Icc τ T)
    (hSuppF : ∀ j y, R < ‖y‖ → f j y = 0) (hSuppK : ∀ j y, R < ‖y‖ → k j y = 0) :
    Tendsto (fun i ↦ letI : Fact (0 < (1 : ℝ)/r i) := ⟨one_div_pos.mpr (hr i)⟩;
      let ψ := physicalCoarseDilatedHeatTensorTest (r := r i) a f k hf hk hfi hki (fun j ↦ hs j i) (fun j ↦ hu j i)
      ∫ x : UnitTorus, ψ (x,x)^2) l
      (𝓝 (∫ x, (∑ j, a j*coarseEuclideanHeatProfile (s₀ j) (f j) x*
        coarseEuclideanHeatProfile (u₀ j) (k j) x)^2)) := by
  have h := tendsto_coarsePeriodic_heatTensor_diagonal_sq_integral (fun i ↦ 1/r i)
    (fun i ↦ one_div_pos.mpr (hr i)) hPeriod a f k s u s₀ u₀ hs₀ hu₀ hSLim hULim hτ hT hR
    hWindow hf hk hfi hki hSuppF hSuppK
  apply h.congr
  intro i
  letI : Fact (0 < (1 : ℝ)/r i) := ⟨one_div_pos.mpr (hr i)⟩
  let f' (j : I) := coarsePeriodicHeatProfileContinuous (L := 1/r i) (hs j i) (f j) (hf j) (hfi j)
  let k' (j : I) := coarsePeriodicHeatProfileContinuous (L := 1/r i) (hu j i) (k j) (hk j) (hki j)
  exact (by
    unfold physicalCoarseDilatedHeatTensorTest unitCoarseDilatedHeatProfile
    rw [← unitCoarseDilatedPairTest_tensor]
    exact (integral_sq_unitCoarseDilatedPair_diagonal (hr i) (coarsePeriodicHeatTensor a f' k')).symm)

set_option maxHeartbeats 1300000 in
theorem physicalFullKernelCellPairing_dilatedHeatTensor_eq_operator
    {Ω I : Type*} [Fintype I] {r Δ : ℝ} [Fact (0 < (1 : ℝ)/r)]
    (hr : 0 < r) (hΔ : 0 < Δ) (V : Ω → UnitTorusOperator)
    (a : I → ℝ) (f k : I → Coordinates 4 → ℝ)
    (hf : ∀ j, Measurable (f j)) (hk : ∀ j, Measurable (k j))
    (hfi : ∀ j, Integrable (f j)) (hki : ∀ j, Integrable (k j))
    {s u : I → ℝ} (hs : ∀ j, 0 < s j) (hu : ∀ j, 0 < u j) (p : Ω) :
    physicalFullKernelCellPairing (mul_pos (sq_pos_of_pos hr) hΔ) V
      (physicalCoarseDilatedHeatTensorTest (r := r) a f k hf hk hfi hki hs hu) univ p =
      ∑ j, (r⁻¹^2*a j) *
        (⟪unitCoarseTestL2 (unitCoarseDilatedHeatProfile (r := r) (add_pos hΔ (hs j)) (f j) (hf j) (hfi j)),
          V p (unitCoarseTestL2 (unitCoarseDilatedHeatProfile (r := r) (add_pos hΔ (hu j)) (k j) (hk j) (hki j)))⟫_ℂ).re := by
  unfold physicalCoarseDilatedHeatTensorTest
  rw [physicalFullKernelCellPairing_tensorTest_eq_heatPair]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [← unitCoarseTestL2_heatConvolution (mul_pos (sq_pos_of_pos hr) hΔ),unitCoarseDilatedHeatProfile,
    coarseRealHeatConvolution_unit_dilation hr hΔ,coarseRealHeatConvolution_periodicProfile hΔ]

end FixedMass
