import PaperAlignment.FormArcReadout
import FixedMass.RareWeakHeatTest
import FixedMass.RareWeakPotentialTestProduct
import FixedMass.RareGeometricRateLimits

/-! Limit of selected effective potentials on each fixed real test.
No bound on the size of the limiting potential is used. -/
noncomputable section
namespace Critical.Shield.Alarm.Weighted
open Filter MeasureTheory PAM4D FixedMass Set Function
open scoped ENNReal FixedMass InnerProductSpace Topology
set_option maxHeartbeats 1300000
set_option maxRecDepth 3500

variable {t η : ℕ → ℝ} {S : ℕ → RealOp} {h : EuclideanRealL2}


theorem heat_test_product (h : EuclideanRealL2) (k : RareWeakPDETest)
    (ht : Tendsto t atTop (𝓝 0)) :
    Tendsto (fun j => ∫ x, h x * (rareEuclideanHeatAtTime (t j) k.asLp x *
      rareEuclideanHeatAtTime (t j) k.asLp x)) atTop (𝓝 (∫ x, h x * (k.value x*k.asLp x))) := by
  let Gk (j : ℕ) := rareScaledHeatFn (t j) k.value
  obtain ⟨B,hB,hB'⟩ := exists_rareSmoothTest_uniform_heat_error k
  obtain ⟨B₀,hB₀⟩ := k.compact.exists_bound_of_continuousOn k.smooth.continuous.continuousOn
  let C₀ := max 0 B₀
  have hC₀ : 0 ≤ C₀ := le_max_left _ _
  have hkB (x : Coordinates 4) : ‖k.value x‖ ≤ C₀ := by
    by_cases h : k.value x = 0
    · rw [h,norm_zero]; exact hC₀
    · exact (hB₀ x (subset_tsupport _ h)).trans (le_max_right _ _)
  let e (j : ℕ) := B*Real.sqrt (t j)
  have he (j : ℕ) : 0 ≤ e j := mul_nonneg hB (Real.sqrt_nonneg _)
  have he₀ : Tendsto e atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero,mul_zero] using (Real.continuous_sqrt.continuousAt.tendsto.comp ht).const_mul B
  have hV : Tendsto (fun j => rareEuclideanHeatAtTime (t j) k.asLp) atTop (𝓝 k.asLp) :=
    (tendsto_rareEuclideanHeatAtTime_zero k.asLp).comp ht
  have hProduct := tendsto_rare_weakPotential_test_product h k.asLp Gk k.value
    (fun j ↦ rareScaledHeatFn_measurable (t j) k.smooth.continuous.measurable) k.smooth.continuous.measurable
    hC₀ hkB e he he₀ (fun j x ↦ hB' (t j) x) _ hV
  refine hProduct.congr' (.of_forall fun j => integral_congr_ae ?_)
  have hS : ⇑(rareEuclideanHeatAtTime (t j) k.asLp) =ᵐ[volume] Gk j :=
    rareEuclideanHeatAtTime_coe_of_toLp (t j) k.value _
  filter_upwards [hS] with x hx
  simp only [hx]

theorem test_bounded (k : RareWeakPDETest) : ∃ A, BoundedTest k.asLp A := by
  let g (x : Coordinates 4) := (1+‖x‖)^12*‖k.value x‖
  have hg : Continuous g := ((continuous_const.add continuous_norm).pow 12).mul k.smooth.continuous.norm
  obtain ⟨A,hA⟩ := k.compact.exists_bound_of_continuousOn hg.continuousOn
  refine ⟨max A 0,⟨k.value,k.smooth.continuous⟩,?_,?_⟩
  · unfold RareWeakPDETest.asLp
    exact MemLp.coeFn_toLp _
  intro x
  change (1+‖x‖)^12*‖k.value x‖ ≤ max A 0
  by_cases hx : k.value x = 0
  · simpa only [hx,norm_zero,mul_zero] using le_max_right A 0
  exact (le_abs_self (g x)).trans ((hA x (subset_tsupport _ hx)).trans (le_max_left _ _))

end Critical.Shield.Alarm.Weighted
