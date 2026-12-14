import FixedMass.PhysicalCoarseLinearHeatTests
import FixedMass.RareLinearDiagonal

/-! The screened start evaluated immediately after its retained prefix
gives the same Hilbert diagonal control for every finite tensor. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal FixedMass Topology

noncomputable section
namespace FixedMass

local instance physicalRareScreenedTensorUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2100000 in
theorem eventually_mgf_physicalRareScreenedTensor_le
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {I J : Type*} [Fintype J] {l : Filter I} [l.IsCountablyGenerated]
    {m δ α c₀ strength H : ℝ} {k₀ : ℕ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hc₀ : 0 < c₀) (hstrength : 0 < strength)
    (hH : 0 ≤ H) (hk₀ : 1 ≤ k₀)
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (L r ε B C : I → ℝ) (hL₀ : ∀ i, 0 < L i) (hL : Tendsto L l atTop)
    (hr : ∀ i, 0 < r i) (hPeriod : Tendsto (fun i ↦ 1/r i) l atTop) (hB : ∀ i, 0 ≤ B i)
    (hScales : ∀ᶠ i in l, r i ≤ 1 ∧ 0 < ε i)
    (N : I → ℕ) (q : ∀ i, Fin (N i) → ScreeningRadius)
    {τ T R : ℝ} (hτ : 0 < τ) (hT : 0 < T) (hR : 0 ≤ R)
    (a : J → ℝ) (f k : J → Coordinates 4 → ℝ)
    (hf : ∀ j, Measurable (f j)) (hk : ∀ j, Measurable (k j))
    (hfi : ∀ j, Integrable (f j)) (hki : ∀ j, Integrable (k j))
    (hSuppF : ∀ j y, R < ‖y‖ → f j y = 0) (hSuppK : ∀ j y, R < ‖y‖ → k j y = 0)
    (F K : J → ℝ≥0) (hF : ∀ j, LipschitzWith (F j) (f j)) (hK : ∀ j, LipschitzWith (K j) (k j))
    (s t : J → I → ℝ) (s₀ t₀ : J → ℝ) (hs : ∀ j i, 0 < s j i) (ht : ∀ j i, 0 < t j i)
    (hs₀ : ∀ j, 0 < s₀ j) (ht₀ : ∀ j, 0 < t₀ j)
    (hSLim : ∀ j, Tendsto (s j) l (𝓝 (s₀ j))) (hTLim : ∀ j, Tendsto (t j) l (𝓝 (t₀ j)))
    (hWindow : ∀ᶠ i in l, ∀ j, s j i ∈ Icc τ T ∧ t j i ∈ Icc τ T)
    (u v : J → EuclideanRealL2) (hu : ∀ j, ⇑(u j) =ᵐ[volume] f j) (hv : ∀ j, ⇑(v j) =ᵐ[volume] k j)
    {θ v₀ tol : ℝ} (htol : 0 < tol) (hVariance : 0 ≤ v₀) :
    let ρ (i : I) := (L i)^(-20:ℝ)*r i
    let hρ (i : I) := mul_pos (Real.rpow_pos_of_pos (hL₀ i) _) (hr i)
    let μ (i : I) := physicalScreeningProductLaw P (L i) (q i)
    let U (i : I) := physicalScreeningOnProduct m hm
      (clampedScreeningInitial (hB i) strength (ε i) (C i) (φ.sample W (ε i)) (φ.measurable_sample W (ε i))) (q i)
    let V (i : I) := fun p ↦ effectivePotential (cutoffGreen m ((ρ i)^2) hm (pow_pos (hρ i) 2)) ((U i).operator p)
    let hΔ (i : I) := mul_pos hα (sq_pos_of_pos (hρ i))
    let X (i : I) (p : Ω × (Fin (N i) → UnitTorusCandidate)) :=
      kernelPair (V i p) (torusOperatorFourierBasis 1 0) (torusOperatorFourierBasis 1 0)
    (∀ᶠ i in l, screeningScheduleInputReach (q i)+ε i*φ.radius ≤ H*ρ i) →
    (∀ᶠ i in l, ∀ᵐ p ∂(μ i), physicalScreeningGapAt m hm (hρ i) δ ((U i).operator p)) →
    (∀ᶠ i in l, ∀ x : UnitTorus,
      (μ i) (physicalRoughKernelGood (hΔ i) (ρ i) (roughThreshold strength (L i) k₀) (V i) x)ᶜ ≤
        ENNReal.ofReal (Real.exp (-(c₀*(L i)*(roughThreshold strength (L i) k₀)^2)))) →
    Tendsto (fun i ↦ (L i : ℂ)*physicalTestedCovariance (μ i) (X i) (X i)) l (𝓝 (v₀ : ℂ)) →
    ∀ᶠ i in l, letI : Fact (0 < (1:ℝ)/r i) := ⟨one_div_pos.mpr (hr i)⟩
      let Ψ := physicalCoarseDilatedHeatTensorTest (r := r i) a f k hf hk hfi hki (fun j ↦ hs j i) (fun j ↦ ht j i)
      let Z := centeredKernelStatistic (μ i) (physicalFullKernelCellPairing (hΔ i) (V i) Ψ univ)
      mgf Z (μ i) (θ*L i) ≤ Real.exp ((θ^2*(v₀*‖∑ j,a j • rareLinearDiagonal (hs₀ j) (t₀ j) (u j) (v j)‖^2)/2+
        tol)*L i) := by
  intro ρ hρ μ U V hΔ X hReach hGap hRough hCov
  have hMGF := eventually_normalized_log_mgf_physical_coarse_linear_heatTensor_le hm hδ hα hc₀ hstrength
    hH hk₀ φ W L r ε B C (fun _ ↦ 1) hL₀ hL hr hPeriod hB
    (hScales.mono fun _ hi ↦ ⟨hi.1,hi.2,zero_lt_one,le_rfl⟩)
    N q hτ hT hR a f k hf hk hfi hki hSuppF hSuppK F K hF hK s t s₀ t₀ hs ht hs₀ ht₀ hSLim hTLim
    hWindow (θ := θ) htol hVariance hReach hGap hRough hCov
  have hNorm := norm_sq_rareLinearDiagonal_finset_sum Finset.univ a s₀ t₀ hs₀ ht₀ u v f k hu hv
  filter_upwards [hMGF] with i hi
  letI : Fact (0 < (1:ℝ)/r i) := ⟨one_div_pos.mpr (hr i)⟩
  dsimp only at hi ⊢
  let Ψ := physicalCoarseDilatedHeatTensorTest (r := r i) a f k hf hk hfi hki (fun j ↦ hs j i) (fun j ↦ ht j i)
  let Z := centeredKernelStatistic (μ i) (physicalFullKernelCellPairing (hΔ i) (V i) Ψ univ)
  let D := ‖∑ j,a j • rareLinearDiagonal (hs₀ j) (t₀ j) (u j) (v j)‖^2
  change mgf Z (μ i) (θ*L i) ≤ Real.exp ((θ^2*(v₀*D)/2+tol)*L i)
  have hLog : Real.log (mgf Z (μ i) (θ*L i))/(L i) ≤ θ^2/2*(v₀*D)+tol := by
    dsimp only [D]
    rw [hNorm]
    simpa only [one_pow,mul_one] using hi
  have hM : 0 ≤ mgf Z (μ i) (θ*L i) := integral_nonneg fun _ ↦ Real.exp_nonneg _
  rcases hM.eq_or_lt with hM₀|hMpos
  · rw [← hM₀]
    exact Real.exp_nonneg _
  · have hExp := Real.exp_le_exp.mpr ((div_le_iff₀ (hL₀ i)).mp hLog)
    rw [Real.exp_log hMpos] at hExp
    exact hExp.trans_eq (by congr 1; ring)

end FixedMass
