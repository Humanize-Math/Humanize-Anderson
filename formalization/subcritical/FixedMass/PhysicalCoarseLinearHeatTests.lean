import FixedMass.PhysicalCoarseHeatTensorLimit
import FixedMass.PhysicalCoarseLinearLimit

/-! Conditional screened branch of v9, §5.1, for its literal fixed
Euclidean tests and mixed heat times. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal FixedMass Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 3000 in
theorem eventually_normalized_log_mgf_physical_coarse_linear_heatTensor_le
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {I J : Type*} [Fintype J] {l : Filter I} [l.IsCountablyGenerated]
    {mass δ α c₀ strength H : ℝ} {k₀ : ℕ}
    (hMass : 0 < mass) (hδ : 0 < δ) (hα : 0 < α) (hc₀ : 0 < c₀) (hstrength : 0 < strength)
    (hH : 0 ≤ H) (hk₀ : 1 ≤ k₀)
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (L r ε B C z : I → ℝ) (hL₀ : ∀ i, 0 < L i) (hL : Tendsto L l atTop)
    (hr : ∀ i, 0 < r i) (hPeriod : Tendsto (fun i ↦ 1/r i) l atTop) (hB : ∀ i, 0 ≤ B i)
    (hScales : ∀ᶠ i in l, r i ≤ 1 ∧ 0 < ε i ∧ 0 < z i ∧ z i ≤ 1)
    (N : I → ℕ) (q : ∀ i, Fin (N i) → ScreeningRadius)
    {τ T R : ℝ} (hτ : 0 < τ) (hT : 0 < T) (hR : 0 ≤ R)
    (a : J → ℝ) (f k : J → Coordinates 4 → ℝ)
    (hf : ∀ j, Measurable (f j)) (hk : ∀ j, Measurable (k j))
    (hfi : ∀ j, Integrable (f j)) (hki : ∀ j, Integrable (k j))
    (hSuppF : ∀ j y, R < ‖y‖ → f j y = 0) (hSuppK : ∀ j y, R < ‖y‖ → k j y = 0)
    (F K : J → ℝ≥0) (hF : ∀ j, LipschitzWith (F j) (f j)) (hK : ∀ j, LipschitzWith (K j) (k j))
    (s u : J → I → ℝ) (s₀ u₀ : J → ℝ) (hs : ∀ j i, 0 < s j i) (hu : ∀ j i, 0 < u j i)
    (hs₀ : ∀ j, 0 < s₀ j) (hu₀ : ∀ j, 0 < u₀ j)
    (hSLim : ∀ j, Tendsto (s j) l (𝓝 (s₀ j))) (hULim : ∀ j, Tendsto (u j) l (𝓝 (u₀ j)))
    (hWindow : ∀ᶠ i in l, ∀ j, s j i ∈ Icc τ T ∧ u j i ∈ Icc τ T)
    {θ v tol : ℝ} (htol : 0 < tol) (hv : 0 ≤ v) :
    let ρ (i : I) := (L i)^(-20 : ℝ)*r i
    let hρ (i : I) : 0 < ρ i := mul_pos (Real.rpow_pos_of_pos (hL₀ i) _) (hr i)
    let μ (i : I) := physicalScreeningProductLaw P (L i) (q i)
    let U (i : I) := physicalScreeningOnProduct mass hMass
      (clampedScreeningInitial (hB i) strength (ε i) (C i) (φ.sample W (ε i)) (φ.measurable_sample W (ε i))) (q i)
    let V (i : I) := fun p ↦ effectivePotential (cutoffGreen mass ((ρ i)^2) hMass (pow_pos (hρ i) 2)) ((U i).operator p)
    let ht (i : I) := mul_pos hα (sq_pos_of_pos (hρ i))
    let X (i : I) (p : Ω × (Fin (N i) → UnitTorusCandidate)) :=
      kernelPair (V i p) (torusOperatorFourierBasis 1 0) (torusOperatorFourierBasis 1 0)
    (∀ᶠ i in l, screeningScheduleInputReach (q i)+ε i*φ.radius ≤ H*ρ i) →
    (∀ᶠ i in l, ∀ᵐ p ∂(μ i), physicalScreeningGapAt mass hMass (hρ i) δ ((U i).operator p)) →
    (∀ᶠ i in l, ∀ x : UnitTorus,
      (μ i) (physicalRoughKernelGood (ht i) (ρ i) (roughThreshold strength (L i) k₀) (V i) x)ᶜ ≤
        ENNReal.ofReal (Real.exp (-(c₀*(L i)*(roughThreshold strength (L i) k₀)^2)))) →
    Tendsto (fun i ↦ (L i : ℂ)*physicalTestedCovariance (μ i) (X i) (X i)) l (𝓝 (v : ℂ)) →
    ∀ᶠ i in l, letI : Fact (0 < (1 : ℝ)/r i) := ⟨one_div_pos.mpr (hr i)⟩
      let Ψ := physicalCoarseDilatedHeatTensorTest (r := r i) a f k hf hk hfi hki (fun j ↦ hs j i) (fun j ↦ hu j i)
      let Z := centeredKernelStatistic (μ i) (physicalFullKernelCellPairing (ht i) (V i) Ψ univ)
      Real.log (mgf Z (μ i) (θ*L i*z i)) / (L i*(z i)^2) ≤ θ^2/2*(v*
        ∫ x, (∑ j, a j*coarseEuclideanHeatProfile (s₀ j) (f j) x*
          coarseEuclideanHeatProfile (u₀ j) (k j) x)^2)+tol := by
  intro ρ hρ μ U V ht X hReach hGap hRough hCov
  let ψ (i : I) :=
    letI : Fact (0 < (1 : ℝ)/r i) := ⟨one_div_pos.mpr (hr i)⟩
    physicalCoarseDilatedHeatTensorTest (r := r i) a f k hf hk hfi hki (fun j ↦ hs j i) (fun j ↦ hu j i)
  let d := ∫ x, (∑ j, a j*coarseEuclideanHeatProfile (s₀ j) (f j) x*
    coarseEuclideanHeatProfile (u₀ j) (k j) x)^2
  have hd : 0 ≤ d := integral_nonneg fun _ ↦ sq_nonneg _
  obtain ⟨A,hA,hAB⟩ := exists_physicalCoarseDilatedHeatTensorTest_bounds hτ hT hR a f k hf hk hfi hki
    hSuppF hSuppK F K hF hK
  have hTest : ∀ᶠ i in l, (∀ x y, ‖ψ i (x,y)‖ ≤ (A/(r i)^2)*coarsePolynomialWeight (r i) x) ∧
      ‖ψ i‖ ≤ A/(r i)^2 ∧
      ∀ ζ : Fin 3 → UnitTorus,
        (∫ x : UnitTorus, |anchoredCoarseCovarianceTest (ψ i) univ x ζ - ψ i (x,x)^2|) ≤
          (A/r i)*uvVertexDiameter (Fin.cons 0 ζ) := by
    filter_upwards [hPeriod.eventually_ge_atTop (2*Real.sqrt T),hWindow] with i hPer hWi
    letI : Fact (0 < (1 : ℝ)/r i) := ⟨one_div_pos.mpr (hr i)⟩
    exact hAB (hr i) hPer (fun j ↦ (hWi j).1) (fun j ↦ (hWi j).2)
  have hDiag : Tendsto (fun i ↦ ∫ x : UnitTorus, ψ i (x,x)^2) l (𝓝 d) :=
    tendsto_physicalCoarseDilatedHeatTensorTest_diagonal_sq r hr hPeriod a f k hf hk hfi hki s u s₀ u₀ hs hu hs₀ hu₀
      hSLim hULim hτ hT hR hWindow hSuppF hSuppK
  exact eventually_normalized_log_mgf_physical_coarse_linear_le hMass hδ hα hc₀ hstrength hA hH hk₀
    φ W L r ε B C z hL₀ hL hr hB hScales N q ψ hTest htol (mul_nonneg hd hv) hDiag hReach hGap hRough hCov

end FixedMass
