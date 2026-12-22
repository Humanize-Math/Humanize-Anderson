import Critical.AnnulusFreeGradientTilt

noncomputable section
namespace Critical.Shield.Spatial.Gate
open PAM4D FixedMass MeasureTheory Metric Fourth Tangent.FreeSum
open scoped FixedMass InnerProductSpace ContinuousMap
local instance gradChangeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local notation "ν" => (volume : Measure UnitTorus)
variable {κ r R : ℝ}


theorem tilt_kernel {a s : ℝ} (hs : 0 < s) (hr : 0 < r)
    (ha : |a| * s ≤ κ*r) (x y : UnitTorus) (Q : C(UnitTorus,ℝ)) :
    Real.exp (-a*(dist y x/r)) * weightedEnergy (2*κ) s y Q ≤
      weightedEnergy κ s y (tilt a r x Q) := by
  let c := Real.exp (-a*(dist y x/r))
  let P := tilt (2*κ) s y Q
  let U := tilt κ s y (tilt a r x Q)
  change c * energy P ≤ energy U
  apply le_of_sq_le_sq _ (energy_nn _)
  rw [mul_pow,energy_sq,energy_sq,← integral_const_mul]
  have hi : Integrable (fun z => (U z)^2) ν := (U.continuous.pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  apply integral_mono_of_nonneg (.of_forall fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) hi
  filter_upwards with z
  change c ^ 2 * (Real.exp (-(2*κ)*(dist z y/s))*Q z)^2 ≤
    (Real.exp (-κ*(dist z y/s))*(Real.exp (-a*(dist z x/r))*Q z))^2
  rw [mul_pow,← mul_assoc,← mul_pow,← mul_assoc,mul_pow (Real.exp _ * Real.exp _)]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (tilt_pointwise hs hr ha x y z) 2)
    (sq_nonneg _)

end Critical.Shield.Spatial.Gate
