import Critical.AnnulusFreeGradientBill
import Critical.SpatialFourthRestricted

noncomputable section
namespace Critical.Shield.Spatial.Fourth
open PAM4D FixedMass MeasureTheory Metric Gate
open scoped FixedMass InnerProductSpace
local instance gradientSplitFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local notation "ν" => (volume : Measure UnitTorus)
variable {κ r R : ℝ}

theorem bill_split (hk : 0 ≤ κ) (hr : 0 < r) (x : UnitTorus) (Q : C(UnitTorus,ℝ)) (R : ℝ) :
    weightedEnergy κ r x Q ≤
      restricted (closedBall x R) Q + Real.exp (-κ*(R/r)) * Gate.energy Q := by
  let c := Real.exp (-κ*(R/r))
  let U := closedBall x R
  let f := fun z => (Q z)^2
  have hf : Integrable f ν := (Q.continuous.pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hc : 0 ≤ c := (Real.exp_pos _).le
  have hq := restricted_nn U Q
  have hn := mul_nonneg hc (energy_nn Q)
  apply le_of_sq_le_sq _ (add_nonneg hq hn)
  refine le_trans (b := restricted U Q^2 + (c * Gate.energy Q)^2) ?_ ?_
  · unfold weightedEnergy
    rw [energy_sq,restricted_sq,mul_pow,energy_sq,← integral_indicator measurableSet_closedBall,
      ← integral_const_mul,← integral_add (hf.indicator measurableSet_closedBall) (hf.const_mul _)]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      ((hf.indicator measurableSet_closedBall).add (hf.const_mul _)) ?_
    filter_upwards with z
    change (Real.exp (-κ*(dist z x/r))*Q z)^2 ≤ U.indicator f z + c^2 * f z
    rw [mul_pow]
    by_cases hz : z ∈ U
    · rw [Set.indicator_of_mem hz]
      refine le_trans ?_ (le_add_of_nonneg_right (show 0 ≤ c^2 * f z from
        mul_nonneg (sq_nonneg _) (sq_nonneg _)))
      have hp : Real.exp (-κ*(dist z x/r)) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr hk) (div_nonneg dist_nonneg hr.le))
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (Real.exp_pos _).le hp)
    rw [Set.indicator_of_not_mem hz,zero_add]
    have hp : Real.exp (-κ*(dist z x/r)) ≤ c := by
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
        (div_le_div_of_nonneg_right (le_of_not_ge (mt mem_closedBall.mpr hz)) hr.le)
        (neg_nonpos.mpr hk))
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le hp 2) (sq_nonneg _)
  · change _ ≤ (restricted U Q + c*Gate.energy Q)^2
    nlinarith only [mul_nonneg hq hn]

theorem bill_pair (hk : 0 ≤ κ) (hr : 0 < r) (x : UnitTorus) (P Q : C(UnitTorus,ℝ)) (R : ℝ) :
    weightedEnergy κ r x (P-Q) ≤
      restricted (closedBall x R) (P-Q) + Real.exp (-κ*(R/r)) * (Gate.energy P + Gate.energy Q) := by
  refine (bill_split hk hr x (P-Q) R).trans ?_
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  rw [← restricted_all,← restricted_all P,← restricted_all Q,restricted,map_sub]
  exact norm_sub_le _ _

end Critical.Shield.Spatial.Fourth
