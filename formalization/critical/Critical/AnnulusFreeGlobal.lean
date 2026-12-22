import Critical.AnnulusFreeQuadMeasure
import Critical.AnnulusFreeCalibration
import FixedMass.PhysicalHeatModePairing

/-! The zeroth Fourier coefficient is recovered from full, uncut cells.
Smoothing does not change this coefficient. -/
noncomputable section
namespace Critical.Tangent.FreeSum.View
open PAM4D MeasureTheory Metric FixedMass Set
open scoped ENNReal FixedMass InnerProductSpace ComplexConjugate
local instance whirlGlobalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance whirlGlobalVolume :
    IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000
local notation "α" => UnitTorus
local notation "σ" => (volume : Measure UnitTorus)
local notation "π₀" => Measure.prod (σ) (σ)
local notation "K" => UnitTorusOperator
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

variable {n : ℕ} {N θ : ℝ} (v : View n N θ)

theorem kernel_zero (T : K) :
    (∫ u, (v.kernel T u).re ∂π₀) = (⟪e₀,T (e₀)⟫_ℂ).re := by
  let t := v.old/16
  have ht : 0 < t := by unfold t; linarith only [v.active]
  have hs : torusHeatSymbol 1 t 0 = 1 := by
    simp [torusHeatSymbol,squareSum,periodicFrequency,gridPoint]
  have he (x : UnitTorus) : torusOperatorModeFn 1 0 x = 1 := by simp [torusOperatorModeFn]
  have hi := (v.kernel_cont T).integrable_of_hasCompactSupport
    (μ:=π₀) (HasCompactSupport.of_compactSpace _)
  have h := integral_physicalHeatSmoothedKernel_modePairing ht T 0 0
  simp only [hs,he,map_one,one_mul] at h
  exact (integral_re hi).trans (congrArg Complex.re h)

def raw (x : UnitTorus) (T : K) (i : Cell n) :=
  (scale n)⁻¹ * ∫ u, ((fun p : α × α => p.1) ⁻¹' ball (tile x i) (1/(n:ℝ)/2)).indicator
    (fun p => (v.kernel T p).re) u ∂π₀

variable [NeZero n]

theorem raw_sum (x : UnitTorus) (T : K) :
    scale n * (∑ i, v.raw x T i) = (⟪e₀,T (e₀)⟫_ℂ).re := by
  let S (i : Cell n) := (fun u : α × α => u.1) ⁻¹' ball (tile x i) (1/(n:ℝ)/2)
  let Y (u : α × α) := (v.kernel T u).re
  have hi : Integrable Y (π₀) := (Complex.continuous_re.comp (v.kernel_cont T)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have he (i : Cell n) : v.raw x T i = (scale n)⁻¹ * ∫ u, (S i).indicator Y u ∂π₀ := rfl
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have hs : 0 < scale n := by unfold scale; positivity
  simp_rw [he]
  have hg (i : Cell n) : MeasurableSet (S i) := measurable_fst measurableSet_ball
  rw [← Finset.mul_sum,← mul_assoc,mul_inv_cancel₀ hs.ne',one_mul,
    ← integral_finset_sum _ (fun i _ => hi.indicator (hg i)),
    ← v.kernel_zero T]
  apply integral_congr_ae
  have ha : ∀ᵐ u : α × α ∂π₀, ∃ i : Cell n, u.1 ∈ ball (tile x i) (1/(n:ℝ)/2) :=
    Measure.quasiMeasurePreserving_fst.ae (cells_ae (n:=n) x)
  filter_upwards [ha] with u hu
  obtain ⟨i,hi'⟩ := hu
  rw [Finset.sum_eq_single i]
  · exact indicator_of_mem (show u ∈ S i from hi') _
  · intro j _ hj
    refine indicator_of_not_mem (s:=S j) ?_ _
    exact fun h => Set.disjoint_left.mp (ball_disjoint_ball
      ((le_of_eq (add_halves _)).trans (tile_far x j i hj))) h hi'
  · simp

end Critical.Tangent.FreeSum.View
