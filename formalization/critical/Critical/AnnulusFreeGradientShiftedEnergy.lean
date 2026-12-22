import Critical.AnnulusFreeGradientOpCut

noncomputable section
namespace Critical.Shield.Spatial.Gate
open PAM4D FixedMass MeasureTheory Metric Fourth Tangent.FreeSum
open scoped FixedMass InnerProductSpace ContinuousMap
local instance gradShiftFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local notation "ν" => (volume : Measure UnitTorus)
variable {κ r R : ℝ}


theorem shifted_energy (hk : 0 ≤ κ) (hr : 0 < r)
    {x y : UnitTorus} (hd : dist y x ≤ r) (Q : C(UnitTorus,ℝ)) :
    weightedEnergy κ r y Q ≤ Real.exp κ * weightedEnergy κ r x Q := by
  let P := tilt κ r x Q
  have hi : Integrable (fun z => (P z)^2) ν := (P.continuous.pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  apply le_of_sq_le_sq _ (mul_nonneg (Real.exp_pos _).le (bill_nn _ _ _ _))
  rw [← tilt_energy,← tilt_energy,mul_pow,energy_sq,energy_sq,← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (hi.const_mul _) ?_
  filter_upwards with z
  have hh : dist z x/r ≤ dist z y/r + 1 := by
    simpa only [add_div,div_self hr.ne'] using div_le_div_of_nonneg_right
      ((dist_triangle z y x).trans (add_le_add le_rfl hd)) hr.le
  have he : Real.exp (-κ*(dist z y/r)) ≤ Real.exp κ * Real.exp (-κ*(dist z x/r)) := by
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left hh hk]
  change (Real.exp (-κ*(dist z y/r)) * Q z)^2 ≤
    Real.exp κ ^2 * (Real.exp (-κ*(dist z x/r)) * Q z)^2
  rw [mul_pow,mul_pow,← mul_assoc,← mul_pow (Real.exp κ)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le he 2) (sq_nonneg _)

end Critical.Shield.Spatial.Gate
