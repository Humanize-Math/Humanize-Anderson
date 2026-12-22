import Critical.AnnulusFreeGradientTilt
import Critical.SpatialFourthMultiplier

noncomputable section
namespace Critical.Shield.Spatial.Gate
open PAM4D FixedMass MeasureTheory Metric Fourth Tangent.FreeSum
open scoped FixedMass InnerProductSpace ContinuousMap
local instance gradOpCutFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local notation "ν" => (volume : Measure UnitTorus)
variable {κ r R : ℝ}


variable {w : ℝ} {x : UnitTorus}
theorem energy_cut_restrict (Q : C(UnitTorus,ℝ)) (hw : 0 < w) :
    energy (cut x R w Q) ≤ restricted (region x R w) Q := by
  apply le_of_sq_le_sq _ (restricted_nn _ _)
  rw [energy_sq,restricted_sq,← integral_indicator (show MeasurableSet (region x R w)
    from measurableSet_closedBall)]
  have hi : Integrable (fun y => (Q y)^2) ν := (Q.continuous.pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (hi.indicator
    (show MeasurableSet (region x R w) from measurableSet_closedBall)) ?_
  filter_upwards with y
  by_cases hy : y ∈ region x R w
  · rw [Set.indicator_of_mem hy,← sq_abs,← sq_abs (Q y)]
    exact pow_le_pow_left₀ (abs_nonneg _) (cut_size x R w Q y) 2
  rw [Set.indicator_of_not_mem hy,cut_far Q hw hy,zero_pow (by decide : 2 ≠ 0)]

theorem weighted_cut_le (Q : C(UnitTorus,ℝ)) :
    weightedEnergy κ r x (cut x R w Q) ≤ weightedEnergy κ r x Q := by
  rw [← tilt_energy,← tilt_energy]
  apply le_of_sq_le_sq _ (energy_nn _)
  have hi : Integrable (fun y => (tilt κ r x Q y)^2) ν :=
    ((tilt κ r x Q).continuous.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [energy_sq,energy_sq]
  refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) hi ?_
  filter_upwards with y
  change (Real.exp (-κ*(dist y x/r)) * cut x R w Q y)^2 ≤ (Real.exp (-κ*(dist y x/r)) * Q y)^2
  rw [mul_pow,mul_pow,← sq_abs (cut x R w Q y),← sq_abs (Q y)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (cut_size x R w Q y) 2)
    (sq_nonneg _)

theorem weighted_cut_restrict (Q : C(UnitTorus,ℝ)) (hw : 0 < w) (hk : 0 ≤ κ) (hr : 0 < r)
    {D : ℝ} (hd : R+2*w ≤ D*r) :
    energy (cut x R w Q) ≤ Real.exp (κ*D) * weightedEnergy κ r x Q := by
  refine (energy_cut_restrict Q hw).trans ((restricted_tilt hk hr x (R+2*w) Q).trans ?_)
  rw [tilt_energy]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left ((div_le_iff₀ hr).mpr hd) hk)) (bill_nn _ _ _ _)

end Critical.Shield.Spatial.Gate
