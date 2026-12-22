import Critical.ContactClusterAll
import Critical.AlarmColumnMix
import Critical.ContactCrudeOrigin

/-! Subtract the actual mean of the restored observations. The
subtracted function cancels in every comparison of two completions. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Alarm Alarm.Mass
open Stay.Source.EndpointKernel Cluster
open scoped FixedMass ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 470000

variable {Z : Type} [MeasurableSpace Z] {j : ℕ} {w c A C : ℝ} {K : Tape j → Edge → ℂ}
  (Q : ProbabilityMeasure Z) (T : Z → Tape j)

local notation "ν₀" => (Q : Measure Z)

def centeredRead (K : Tape j → Edge → ℂ) (z : Tape j) (p : Edge) : ℂ :=
  K z p - ∫ u, K (T u) p ∂ν₀

namespace LocalKernel

variable (h : LocalKernel K w A C c) (hw : 0 < w) (hc : 0 < c) (hC : 0 ≤ C)

include h hw in
theorem slope (z : Tape j) (x v : UnitTorus) :
    ‖K z (x,v)‖ ≤ C/w^4 * Real.exp (-(c*(dist x v/w))) := by
  rw [div_mul_eq_mul_div,le_div_iff₀' (by positivity)]
  exact h.size z x v

include h hw hc hC in
theorem bound (ht : Measurable T) (p : Edge) :
    CBound (fun z => K (T z) p) (C/w^4) := by
  refine ⟨(h.meas p).comp ht,by positivity,fun z => (h.slope hw (T z) p.1 p.2).trans ?_⟩
  exact mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))

include h hw hc hC in
theorem zero_avg (ht : Measurable T) (p : Edge) :
    (∫ z, centeredRead Q T K (T z) p ∂ν₀) = 0 := by
  unfold centeredRead
  rw [integral_sub ((h.bound T hw hc hC ht p).integrable) (integrable_const _)]
  simp

include h hw hC in
theorem centered (ht : Measurable T) : LocalKernel (centeredRead Q T K) w A (2*C) c := by
  refine ⟨fun p => (h.meas p).sub measurable_const,?_,?_⟩
  · intro z x v
    have hh : CBound (fun u => K (T u) (x,v)) (C/w^4 * Real.exp (-(c*(dist x v/w)))) :=
      ⟨(h.meas _).comp ht,by positivity,fun u => h.slope hw (T u) x v⟩
    refine (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      (add_le_add (h.slope hw z x v) (hh.average (μ := ν₀)))) (pow_nonneg hw.le 4)).trans_eq ?_
    field_simp
    ring
  · intro R hr z t x hx v
    rw [centeredRead,centeredRead,sub_sub_sub_cancel_right]
    exact (h.localize hr hx v).trans (mul_le_mul_of_nonneg_right
      (by linarith only [hC]) (Real.exp_pos _).le)

end LocalKernel
end Critical.Shield.Method
