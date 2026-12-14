import FixedMass.PhysicalRareLinearTestSum
import FixedMass.PhysicalCoarsePointGaussian
import FixedMass.RareLinearDiagonal
import FixedMass.PhysicalScreeningEmptySchedule

/-! The finite raw Gaussian tensor mgf has the Hilbert diagonal norm
and is evaluated on the same full screening configuration. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

set_option maxHeartbeats 1700000 in
theorem eventually_mgf_physicalRareRawTensor_le
    {Ω I ι : Type*} [MeasurableSpace Ω] [Fintype I] {P : Measure Ω} [IsProbabilityMeasure P]
    {l : Filter ι} [l.IsCountablyGenerated]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (r ε : ι → ℝ) (hr : ∀ i, 0 < r i) (hPeriod : Tendsto (fun i ↦ 1/r i) l atTop)
    (hε : ∀ i, 0 < ε i) (hε₁ : ∀ᶠ i in l, ε i < 1)
    (N : ι → ℕ) (Q : ∀ i, Fin (N i) → ScreeningRadius)
    (θ strength : ℝ) (c : I → ℝ) (f k : I → Coordinates 4 → ℝ)
    (hf : ∀ j, Measurable (f j)) (hk : ∀ j, Measurable (k j))
    (hfi : ∀ j, Integrable (f j)) (hki : ∀ j, Integrable (k j))
    (s t : I → ι → ℝ) (s₀ t₀ : I → ℝ) (hs : ∀ j i, 0 < s j i) (ht : ∀ j i, 0 < t j i)
    (hs₀ : ∀ j, 0 < s₀ j) (ht₀ : ∀ j, 0 < t₀ j)
    (hSLim : ∀ j, Tendsto (s j) l (𝓝 (s₀ j))) (hTLim : ∀ j, Tendsto (t j) l (𝓝 (t₀ j)))
    {τ T R : ℝ} (hτ : 0 < τ) (hT : 0 < T) (hR : 0 ≤ R)
    (hWindow : ∀ᶠ i in l, ∀ j, s j i ∈ Icc τ T ∧ t j i ∈ Icc τ T)
    (hSuppF : ∀ j y, R < ‖y‖ → f j y = 0) (hSuppK : ∀ j y, R < ‖y‖ → k j y = 0)
    (u v : I → EuclideanRealL2) (hu : ∀ j, ⇑(u j) =ᵐ[volume] f j) (hv : ∀ j, ⇑(v j) =ᵐ[volume] k j)
    {v₀ η : ℝ} (hVariance : strength^2 ≤ v₀) (hη : 0 < η) :
    ∀ᶠ i in l, letI : Fact (0 < (1:ℝ)/r i) := ⟨one_div_pos.mpr (hr i)⟩
      let F (j : I) := unitCoarseDilatedHeatProfile (r := r i) (hs j i) (f j) (hf j) (hfi j)
      let K (j : I) := unitCoarseDilatedHeatProfile (r := r i) (ht j i) (k j) (hk j) (hki j)
      let ψ := diagonalTensorTest (fun j ↦ (r i)⁻¹^2*c j) F K
      let L := logCutoff (ε i)
      let Z := microscopicGaussianPairing φ W (ε i) (coupling strength (ε i)) ψ
      mgf (Z ∘ Prod.fst) (physicalScreeningProductLaw P L (Q i)) (θ*L) ≤
        Real.exp ((θ^2*(v₀*‖∑ j,c j • rareLinearDiagonal (hs₀ j) (t₀ j) (u j) (v j)‖^2)/2+η)*L) := by
  have hMGF := eventually_normalized_microscopicGaussianPairing_heatTensor_log_mgf_le φ W r ε (fun _ ↦ 1)
    hr hPeriod ((Filter.Eventually.of_forall hε).and hε₁)
    (Filter.Eventually.of_forall fun _ ↦ zero_lt_one) θ strength c f k hf hk hfi hki
    s t s₀ t₀ hs ht hs₀ ht₀ hSLim hTLim hτ hT hR hWindow hSuppF hSuppK hη
  have hNorm := norm_sq_rareLinearDiagonal_finset_sum Finset.univ c s₀ t₀ hs₀ ht₀ u v f k hu hv
  filter_upwards [hMGF,hε₁] with i hi hεlt
  letI : Fact (0 < (1:ℝ)/r i) := ⟨one_div_pos.mpr (hr i)⟩
  dsimp only at hi ⊢
  let ψ := diagonalTensorTest (fun j ↦ (r i)⁻¹^2*c j)
    (fun j ↦ unitCoarseDilatedHeatProfile (r := r i) (hs j i) (f j) (hf j) (hfi j))
    (fun j ↦ unitCoarseDilatedHeatProfile (r := r i) (ht j i) (k j) (hk j) (hki j))
  let L := logCutoff (ε i)
  let Z := microscopicGaussianPairing φ W (ε i) (coupling strength (ε i)) ψ
  let D := ‖∑ j,c j • rareLinearDiagonal (hs₀ j) (t₀ j) (u j) (v j)‖^2
  have hL : 0 < L := logCutoff_pos (hε i) hεlt
  have hLog : Real.log (mgf Z P (θ*L))/L ≤ θ^2/2*strength^2*D+η := by
    dsimp only [D]
    rw [hNorm]
    simpa only [one_pow,mul_one] using hi
  have hV : θ^2/2*strength^2*D+η ≤ θ^2*(v₀*D)/2+η := by
    calc
      _ ≤ (θ^2/2*v₀)*D+η := add_le_add_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hVariance (by positivity : 0 ≤ θ^2/2)) (sq_nonneg _)) η
      _ = _ := by ring
  have hI := integrable_exp_microscopicGaussianPairing φ W (hε i) (coupling strength (ε i)) ψ (θ*L)
  have hPos : 0 < mgf Z P (θ*L) := mgf_pos hI
  have hExp := Real.exp_le_exp.mpr ((div_le_iff₀ hL).mp (hLog.trans hV))
  rw [Real.exp_log hPos] at hExp
  let μ := physicalScreeningProductLaw P L (Q i)
  have hF := measurePreserving_physicalScreeningProductLaw_fst P L (Q i)
  change mgf (Z ∘ Prod.fst) μ (θ*L) ≤ _
  have hMap : AEStronglyMeasurable (fun ω ↦ Real.exp ((θ*L)*Z ω)) (Measure.map Prod.fst μ) := by
    rw [hF.map_eq]
    exact hI.aestronglyMeasurable
  have hEq : mgf (Z ∘ Prod.fst) μ (θ*L) = mgf Z P (θ*L) := by
    have h := integral_map hF.measurable.aemeasurable hMap
    rw [hF.map_eq] at h
    exact h.symm
  rwa [hEq]

end FixedMass
