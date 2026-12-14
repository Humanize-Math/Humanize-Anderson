import FixedMass.PhysicalRoughMoments
import FixedMass.PhysicalHeatKernelSpatialDecay
import FixedMass.CumulantCrudeGeometry

/-! Uniform control of the rescaled rough envelope by the screened gap,
and the fixed-order moment consequence of the one-threshold rough bound. -/

open Filter MeasureTheory PAM4D
open scoped ENNReal FixedMass
noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem exists_physicalRoughKernelEnvelope_le_of_gap {m δ α : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω]
      {r : ℝ} (hr : 0 < r), r ≤ 1 → 2 * Real.pi * r ≤ 1 → 4 * (α * r ^ 2) ≤ 1 →
      ∀ (U : ScreeningPotentialSection Ω) (ω : Ω),
      physicalScreeningGapAt m hm hr δ (U.operator ω) →
      ∀ (x y : UnitTorus),
      let K := cutoffGreen m (r ^ 2) hm (pow_pos hr 2)
      let ht := mul_pos hα (sq_pos_of_pos hr)
      physicalRoughKernelEnvelope ht r (effectivePotential K (U.operator ω)) x y ≤ C := by
  obtain ⟨B,γ,hB,hγ,hDecay⟩ := exists_physicalHeatSmoothedKernel_exponential_decay hm hδ hα
  let A : ℝ := (1 + (16 + 1) / γ) ^ (16 : ℕ)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  refine ⟨A * B,mul_nonneg hA hB,?_⟩
  intro Ω _ r hr hr₁ hr₂ hr₃ U ω hg x y K ht
  let d := dist x y / r
  have hPoly : (1 + d) ^ 16 ≤ A * Real.exp (γ * d) := by
    simpa only [A,Nat.cast_ofNat] using one_add_pow_le_scaled_exp hγ (div_nonneg dist_nonneg hr.le) 16
  have hNorm : ‖physicalHeatSmoothedKernel ht (effectivePotential K (U.operator ω)) (x,y)‖ ≤
      B * r⁻¹ ^ 6 * Real.exp (-(γ * d)) := by
    simpa only [d, neg_mul] using hDecay hr hr₁ hr₂ hr₃ U ω hg x y
  unfold physicalRoughKernelEnvelope
  change r ^ 6 * (1 + d) ^ 16 * _ ≤ _
  calc
    _ ≤ (r ^ 6 * (A * Real.exp (γ * d))) * (B * r⁻¹ ^ 6 * Real.exp (-(γ * d))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hPoly (pow_nonneg hr.le _)) hNorm (norm_nonneg _) (by positivity)
    _ = (r ^ 6 * r⁻¹ ^ 6) * (Real.exp (γ * d) * Real.exp (-(γ * d))) * (A * B) := by ring
    _ = A * B := by rw [← mul_pow, mul_inv_cancel₀ hr.ne', one_pow, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, one_mul, one_mul]

theorem eventually_integral_screenedRoughKernelSupremum_pow {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {m δ α c strength : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hc : 0 < c) (hstrength : 0 < strength)
    {k₀ : ℕ} (hk₀ : 1 ≤ k₀) (k : ℕ) {r : ℝ → ℝ} (hr : ∀ L, 0 < r L)
    (U : ℝ → ScreeningPotentialSection Ω)
    (hScale : ∀ᶠ L in atTop, r L ≤ 1 ∧ 2 * Real.pi * r L ≤ 1 ∧ 4 * (α * r L ^ 2) ≤ 1)
    (hGap : ∀ᶠ L in atTop, ∀ᵐ ω ∂P, physicalScreeningGapAt m hm (hr L) δ ((U L).operator ω)) :
    let ht (L : ℝ) := mul_pos hα (sq_pos_of_pos (hr L))
    let K (L : ℝ) := cutoffGreen m (r L ^ 2) hm (pow_pos (hr L) 2)
    let V (L : ℝ) (ω : Ω) := effectivePotential (K L) ((U L).operator ω)
    (∀ᶠ L in atTop, ∀ x : UnitTorus, P (physicalRoughKernelGood (ht L) (r L)
      (roughThreshold strength L k₀) (V L) x)ᶜ ≤
        ENNReal.ofReal (Real.exp (-(c * L * roughThreshold strength L k₀ ^ 2)))) →
    ∀ᶠ L in atTop, ∀ x : UnitTorus,
      (∫ ω, physicalRoughKernelSupremum (ht L) (r L) (V L ω) x ^ k ∂P) ≤
        2 * roughThreshold strength L k₀ ^ k := by
  intro ht K V hTail
  obtain ⟨C,hC,hUniform⟩ := exists_physicalRoughKernelEnvelope_le_of_gap hm hδ hα
  refine eventually_integral_physicalRoughKernelSupremum_pow P hc hstrength hC hk₀ k ht hr V ?_ ?_ hTail
  · intro L f
    exact measurable_effectivePotential_total_apply (U L).operator (U L).bound_nonneg (U L).operator_norm_le
      (U L).operator_measurable m (r L ^ 2) hm (pow_pos (hr L) 2) f
  · filter_upwards [hScale,hGap] with L hs hg
    exact hg.mono fun ω hω ↦ hUniform (hr L) hs.1 hs.2.1 hs.2.2 (U L) ω hω

end FixedMass
