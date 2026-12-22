import Critical.OuterSums
import Critical.StayTrace

/-! Microscopic estimates with the actual variance in each mode.
Above the scale ε the multiplier profits from the heat envelope.
At shorter scales a total energy bound pays for the unsmoothed modes. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Finset
open scoped FixedMass InnerProductSpace ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 140000
variable {Ω : Type*} [MeasurableSpace Ω] {Q : ProbabilityMeasure Ω} {U : Ω → UnitTorusL2}
  {A B : ℝ} {a : Setup Ω}

def power (Q : ProbabilityMeasure Ω) (U : Ω → UnitTorusL2) (j : Grid 4) :=
  ∫ x, ‖(torusOperatorFourierBasis 1).repr (U x) j‖^2 ∂(Q : Measure Ω)

theorem power_nonneg (j : Grid 4) : 0 ≤ power Q U j :=
  integral_nonneg (fun _ => sq_nonneg _)

structure Energy (Q : ProbabilityMeasure Ω) (U : Ω → UnitTorusL2) (ε A B : ℝ) : Prop where
  positive : 0 ≤ A
  uniform : 0 ≤ B
  mass : Second (Q : Measure Ω) U (A/ε^4)
  modes : Variance Q U (fun _ => B)

namespace Energy
variable (h : Energy Q U a.i.ε A B)

include h in
theorem total (t : Finset (Grid 4)) :
    ∑ j ∈ t, power Q U j ≤ A/a.i.ε^4 := by
  let e := (torusOperatorFourierBasis 1).repr
  have hm := fun j (_ : j ∈ t) => h.modes.integrable j
  unfold power
  rw [← integral_finset_sum t hm]
  refine (integral_mono (integrable_finset_sum t hm) h.mass.integrable ?_).trans h.mass.bound
  intro x
  have he : HasSum (fun j => ‖e (U x) j‖^2) (‖U x‖^2) := by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,LinearIsometryEquiv.norm_map] using
      lp.hasSum_norm (by norm_num : (0:ℝ) < (2:ℝ≥0∞).toReal) (e (U x))
  exact (he.summable.sum_le_tsum t (fun j _ => sq_nonneg _)).trans_eq he.tsum_eq

include h in
theorem first (hL : 1 ≤ a.i.length) (t : Finset (Grid 4)) :
    ∑ j ∈ t, a.coeff j * power Q U j ≤ (A+B*Setup.sumCost)/a.i.ε^2 := by
  let w (j) := Real.exp (-a.i.ε^2*matrixSymbol a.G j)
  have he := a.i.positive
  refine le_trans ?_ ((add_le_add (mul_le_mul_of_nonneg_left (h.total t) (sq_nonneg a.i.ε))
    (mul_le_mul_of_nonneg_left (a.sum_bounds hL t).2.1 h.uniform)).trans_eq ?_)
  · rw [mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    have hw : 0 ≤ w j := (Real.exp_pos _).le
    have hc := a.coeff_nonneg j
    refine (mul_le_mul_of_nonneg_right (a.coeff_split j) (power_nonneg j)).trans ?_
    rw [add_mul]
    exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left (h.modes.bound j)
      (mul_nonneg hw hc)).trans_eq (by unfold w; ring))
  · field_simp
    ring

def allowance (L A B : ℝ) := 2*A+2*B*(Setup.sumCost*(1+Real.log L))

include h in
theorem square (hL : 1 ≤ a.i.length) (t : Finset (Grid 4)) :
    ∑ j ∈ t, (a.coeff j)^2 * power Q U j ≤ allowance a.i.length A B := by
  have he := a.i.positive
  have hb := h.uniform
  refine le_trans ?_ ((add_le_add
    (mul_le_mul_of_nonneg_left (h.total t) (by positivity : 0 ≤ 2*a.i.ε^4))
    (mul_le_mul_of_nonneg_left (a.sum_bounds hL t).2.2 (by positivity : 0 ≤ 2*B))).trans_eq ?_)
  · rw [mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    let w := Real.exp (-a.i.ε^2*matrixSymbol a.G j)
    have hw : 0 < w := Real.exp_pos _
    have hu : w ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) ((matrixHeat a.G a.cube).pos j).le)
    have hh : (a.coeff j)^2 ≤ 2*a.i.ε^4 + 2*((a.coeff j)^2*w) := by
      refine (pow_le_pow_left₀ (a.coeff_nonneg j) (a.coeff_split j) 2).trans ?_
      change (a.i.ε^2+w*a.coeff j)^2 ≤ _
      nlinarith only [sq_nonneg (a.i.ε^2-w*a.coeff j),mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_left hw.le hu) (sq_nonneg (a.coeff j))]
    refine (mul_le_mul_of_nonneg_right hh (power_nonneg j)).trans ?_
    rw [add_mul]
    exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left (h.modes.bound j)
      (by positivity : 0 ≤ 2*((a.coeff j)^2*w))).trans_eq (by unfold w; ring))
  · unfold allowance
    field_simp
    ring

include h in
theorem cooled (hL : 1 ≤ a.i.length) :
    Second (Q : Measure Ω) (fun x => a.heat (U x))
      (B*(Setup.sumCost/(a.i.ε^2*a.i.length)^2)) := by
  apply h.modes.multiplier a.heat a.wave a.heat_repr
  intro t
  simp only [← sum_mul]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (a.sum_bounds hL t).1 h.uniform

include h in
theorem smoothed (hL : 1 ≤ a.i.length) :
    Second (Q : Measure Ω) (fun x => (a.K (U x):UnitTorusL2)) (allowance a.i.length A B) := by
  have hp : Variance Q U (power Q U) := ⟨h.modes.integrable,fun _ => le_rfl⟩
  have hs := hp.multiplier _ _ a.kernelOp_repr (h.square hL)
  simpa only [a.kernelOp_eq] using hs

end Energy
end Critical.Trajectory.FirstContact.Outer
