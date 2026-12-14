import FixedMass.RareMarkedActualAddition

/-! In the ordinary rare profile, the later additions vanish at every
fixed relative scale. The physical response is bounded in the iterated
limit, so it can also test this vanishing strongly. -/

open Filter Function MeasureTheory Metric PAM4D Set
open scoped ENNReal InnerProductSpace FixedMass Topology

noncomputable section
namespace FixedMass
namespace RareRayleighScales

local instance rareOrdinaryAddedTestUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1500000 in
theorem tendsto_centeredOrdinary_added_test_zero (d : RareRayleighScales)
    {Ω : Type*} [MeasurableSpace Ω] {m δ α : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α)
    (U : ℕ → ℕ → ScreeningPotentialSection Ω) (ω : ℕ → Ω)
    (k : EuclideanRealL2) (z : ℕ × ℕ → EuclideanRealL2)
    (hGap : ∀ j n, physicalScreeningGapAt m hm (Real.sqrt_pos.mpr (d.hτ₀ j n)) δ ((U j n).operator (ω n)))
    (hz : ∀ j, Tendsto (fun n ↦ z (j,n)) atTop (𝓝 0)) :
    Tendsto (fun p ↦ ⟪d.centeredMarkedResponse hm hα (fun j n ↦ (U j n).operator (ω n)) p k,z p⟫_ℝ)
      rareIteratedLimit (𝓝 0) := by
  let W := d.centeredMarkedResponse hm hα (fun j n ↦ (U j n).operator (ω n))
  let C := (m+1+α⁻¹)/δ
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hG (j n : ℕ) (u : UnitTorusDomain) : (δ/d.τ j n)*‖(u : UnitTorusL2)‖^2 ≤
      (⟪(u : UnitTorusL2),screenedOperator m (d.τ j n) hm (d.hτ₀ j n)
        ((U j n).operator (ω n)) u⟫_ℂ).re := by
    simpa only [physicalScreeningGapAt,Real.sq_sqrt (d.hτ₀ j n).le] using hGap j n u
  have hW : ∀ᶠ p in rareIteratedLimit, ‖W p‖ ≤ C :=
    d.centeredMarkedResponse_eventually_norm_le hm hδ hα U (fun _ n ↦ ω n) hG
  have hZ : Tendsto z rareIteratedLimit (𝓝 0) :=
    tendsto_rareIteratedLimit_of_fixed_limits (b := fun _ ↦ 0) hz tendsto_const_nhds
  have hLim : Tendsto (fun p ↦ (C*‖k‖)*‖z p‖) rareIteratedLimit (𝓝 0) := by
    simpa only [norm_zero,mul_zero] using hZ.norm.const_mul (C*‖k‖)
  have hBound : ∀ᶠ p in rareIteratedLimit, ‖⟪W p k,z p⟫_ℝ‖ ≤ (C*‖k‖)*‖z p‖ := by
    filter_upwards [hW] with p hp
    exact (norm_inner_le_norm (𝕜 := ℝ) _ _).trans (mul_le_mul_of_nonneg_right
      (((W p).le_opNorm k).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _))) (norm_nonneg _))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [sub_zero]
  exact squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) hBound hLim

end RareRayleighScales
end FixedMass
