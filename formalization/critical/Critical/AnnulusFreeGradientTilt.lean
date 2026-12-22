import Critical.AnnulusFreeGradientSplit
import Critical.AnnulusFreeExponential

noncomputable section
namespace Critical.Shield.Spatial.Gate
open PAM4D FixedMass MeasureTheory Metric Fourth Tangent.FreeSum
open scoped FixedMass InnerProductSpace ContinuousMap
local instance gradientTiltFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local notation "ν" => (volume : Measure UnitTorus)
variable {κ r R : ℝ}

/-- The same spatial weight can be pulled through a whole triangular system. -/
def tilt (κ r : ℝ) (x : UnitTorus) : C(UnitTorus,ℝ) →ₗ[ℝ] C(UnitTorus,ℝ) where
  toFun Q := ⟨fun y => Real.exp (-κ*(dist y x/r))*Q y, by fun_prop⟩
  map_add' _ _ := by ext; simp [mul_add]
  map_smul' c Q := by ext; simp [mul_left_comm]

theorem zero_tilt (r : ℝ) (x : UnitTorus) (Q : C(UnitTorus,ℝ)) :
    tilt 0 r x Q = Q := by
  ext y
  change Real.exp (-(0:ℝ)*(dist y x/r))*Q y = _
  simp

theorem tilt_energy (κ r : ℝ) (x : UnitTorus) (Q : C(UnitTorus,ℝ)) :
    energy (tilt κ r x Q) = weightedEnergy κ r x Q := rfl

theorem restricted_tilt (hk : 0 ≤ κ) (hr : 0 < r) (x : UnitTorus) (R : ℝ)
    (Q : C(UnitTorus,ℝ)) :
    restricted (closedBall x R) Q ≤ Real.exp (κ*(R/r)) * energy (tilt κ r x Q) := by
  let c := Real.exp (κ*(R/r))
  let P := tilt κ r x Q
  have hp : Integrable (fun y => (P y)^2) ν :=
    (P.continuous.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he := energy_nn P
  change _ ≤ c * energy P
  apply (sq_le_sq₀ (restricted_nn _ _) (mul_nonneg (Real.exp_pos _).le he)).mp
  rw [restricted_sq,mul_pow,energy_sq,← integral_const_mul,← integral_indicator measurableSet_closedBall]
  refine integral_mono_of_nonneg (.of_forall fun y => Set.indicator_nonneg (fun _ _ => sq_nonneg _) y)
    (hp.const_mul _) ?_
  filter_upwards with y
  by_cases hy : y ∈ closedBall x R
  · rw [Set.indicator_of_mem hy]
    change Q y ^ 2 ≤ c^2*(Real.exp (-κ*(dist y x/r)) * Q y)^2
    rw [mul_pow,← mul_assoc,← mul_pow]
    refine le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ ?_)
    unfold c
    rw [← Real.exp_add,Real.one_le_exp_iff,neg_mul,← sub_eq_add_neg]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (mem_closedBall.mp hy) hr.le) hk)
  rw [Set.indicator_of_not_mem hy]
  exact mul_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Moving one exponential weight through a local kernel spends its slope,
independently of the number of grid levels. -/
theorem tilt_pointwise {a s : ℝ} (hs : 0 < s) (hr : 0 < r)
    (ha : |a| * s ≤ κ*r) (x y z : UnitTorus) :
    Real.exp (-a*(dist y x/r)) * Real.exp (-(2*κ)*(dist z y/s)) ≤
      Real.exp (-κ*(dist z y/s)) * Real.exp (-a*(dist z x/r)) := by
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  have hw : |dist z x - dist y x| ≤ dist z y := by
    exact abs_dist_sub_le z y x
  have hl : a * (dist z x - dist y x) ≤ |a| * dist z y :=
    (le_abs_self _).trans ((abs_mul _ _).le.trans
      (mul_le_mul_of_nonneg_left hw (abs_nonneg _)))
  have ht := (mul_le_mul_of_nonneg_right hl hs.le).trans (show _ ≤ κ*r*dist z y by
    rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right ha dist_nonneg)
  field_simp
  rw [mul_comm s r,div_le_div_iff_of_pos_right (mul_pos hr hs)]
  linarith only [ht]

end Critical.Shield.Spatial.Gate
