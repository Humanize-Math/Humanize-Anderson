import PAM4D.NoiseGrowingEnvelope
import PAM4D.NoisePhysicalScaling

/-! Almost-sure linear growth of a fixed Euclidean mollification. -/

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

noncomputable section

namespace PAM4D

theorem WhiteNoiseLaw.ae_linear_growth_of_test_bounds
    {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω] {ρ : Measure E} {P : Measure Ω}
    (W : WhiteNoiseLaw ρ P) (test : Coordinates 4 → Lp ℝ 2 ρ) (ξ : Coordinates 4 → Ω → ℝ)
    (hξ : ∀ x, ξ x =ᵐ[P] W.evaluate (test x)) (hCont : ∀ ω, Continuous (fun x => ξ x ω))
    {d S : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1) (hS : 0 < S)
    (hBase : ∀ z, ‖test z‖ ≤ S)
    (hLip : ∀ z w, dist z w < 3 * d → ‖test z - test w‖ ≤ (S / (3 * d)) * dist z w) :
    ∀ᵐ ω ∂P, ∃ A : ℝ, 0 ≤ A ∧ ∀ z, |ξ z ω| ≤ A * (1 + ‖z‖) := by
  obtain ⟨C, hC, hsum⟩ := gaussian_lattice_norm_sq_sum
  let bad := {ω | ¬ ∃ A : ℝ, 0 ≤ A ∧ ∀ z : Coordinates 4, |ξ z ω| ≤ A * (1 + ‖z‖)}
  let a (k : Grid 4) := ‖gridPoint d k‖
  let badCell (u : ℝ) (k : Grid 4) :=
    {ω | ∃ z ∈ noiseCell4 (gridPoint d k) d, 66 * S * (u + a k) < |ξ z ω|}
  have hTail {u : ℝ} (hu : 1 ≤ u) (k : Grid 4) :
      P (badCell u k) ≤ ENNReal.ofReal (1026 * Real.exp (-(u ^ 2))) *
        ENNReal.ofReal (Real.exp (-(a k ^ 2))) := by
    refine (W.noiseCell4_abs_gaussian_tail test ξ hξ hCont hd hS
      (hu.trans (le_add_of_nonneg_right (norm_nonneg _))) hBase hLip (gridPoint d k)).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add]
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [Real.exp_le_exp]
    nlinarith [mul_nonneg (show 0 ≤ u by linarith) (norm_nonneg (gridPoint d k))]
  have hSub {u : ℝ} (hu : 1 ≤ u) : bad ⊆ ⋃ k, badCell u k := by
    intro ω hω
    apply Classical.byContradiction
    intro hOff
    refine hω ⟨66 * S * (u + d + 1), by positivity, ?_⟩
    intro z
    obtain ⟨k, hk⟩ := exists_mem_noiseCell4 hd z
    have hZ : |ξ z ω| ≤ 66 * S * (u + a k) := le_of_not_gt fun h =>
      hOff (mem_iUnion.mpr ⟨k, z, hk, h⟩)
    refine hZ.trans ((mul_le_mul_of_nonneg_left (add_le_add_left (noiseCell4_dist_anchor hd hk) u)
      (by positivity)).trans ?_)
    have hN := mul_nonneg (show 0 ≤ u + d by positivity) (norm_nonneg z)
    have hN' := mul_le_mul_of_nonneg_left
      (show u + (‖z‖ + d) ≤ (u + d + 1) * (1 + ‖z‖) by nlinarith) (show 0 ≤ 66 * S by positivity)
    simpa only [mul_assoc] using hN'
  have hBad {u : ℝ} (hu : 1 ≤ u) :
      P bad ≤ ENNReal.ofReal ((1026 * (C * (d ^ 4)⁻¹)) * Real.exp (-(u ^ 2))) := by
    calc
      _ ≤ P (⋃ k, badCell u k) := measure_mono (hSub hu)
      _ ≤ ∑' k, P (badCell u k) := measure_iUnion_le _
      _ ≤ ∑' k, ENNReal.ofReal (1026 * Real.exp (-(u ^ 2))) * ENNReal.ofReal (Real.exp (-(a k ^ 2))) :=
        ENNReal.tsum_le_tsum (hTail hu)
      _ = _ := ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal (1026 * Real.exp (-(u ^ 2))) * ENNReal.ofReal (C * (d ^ 4)⁻¹) :=
        mul_le_mul_left' (hsum hd hd₁) _
      _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
  have hPow : Tendsto (fun u : ℝ => u ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
  have hExp : Tendsto (fun u : ℝ => Real.exp (-(u ^ 2))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hPow)
  have hLim : Tendsto (fun u : ℝ => ENNReal.ofReal ((1026 * (C * (d ^ 4)⁻¹)) * Real.exp (-(u ^ 2))))
      atTop (𝓝 0) := by
    simpa only [mul_zero, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hExp.const_mul (1026 * (C * (d ^ 4)⁻¹)))
  exact ae_iff.mpr (le_antisymm (ge_of_tendsto hLim
    ((eventually_ge_atTop (1 : ℝ)).mono fun _ hu => hBad hu)) (zero_le _))

/-- Every fixed physical mollification at cutoff at most one has a
sample-dependent finite linear envelope, almost surely. -/
theorem physicalEuclideanWhiteNoise_ae_linear_growth {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (W : WhiteNoiseLaw (volume : Measure (Coordinates 4)) P)
    {ε R B K : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (hR : 0 ≤ R) (hB₀ : 0 ≤ B) (hK₀ : 0 ≤ K)
    {φ : Coordinates 4 → ℝ} (hφ : Measurable φ) (hSupport : ∀ z, R < ‖z‖ → φ z = 0)
    (hB : ∀ z, |φ z| ≤ B) (hK : ∀ z w, |φ z - φ w| ≤ K * dist z w)
    (ξ : Coordinates 4 → Ω → ℝ)
    (hξ : ∀ z, ξ z =ᵐ[P] W.evaluate (euclideanMollifierNoiseTest
      (realMollifierDilation4_measurable ε hφ) (realMollifierDilation4_support hε hSupport)
      (realMollifierDilation4_abs_bound hε hB) z))
    (hCont : ∀ ω, Continuous (fun x => ξ x ω)) :
    ∀ᵐ ω ∂P, ∃ A : ℝ, 0 ≤ A ∧ ∀ z, |ξ z ω| ≤ A * (1 + ‖z‖) := by
  obtain ⟨hNorm, hDiff⟩ := physicalEuclideanNoiseTest_bounds hε hR hB₀ hK₀ hφ hSupport hB hK
  exact W.ae_linear_growth_of_test_bounds _ ξ hξ hCont hε hε₁
    (div_pos (physicalNoiseScale_pos hR hB₀ hK₀) (sq_pos_of_pos hε)) hNorm (fun x y h => hDiff x y h.le)

end PAM4D
