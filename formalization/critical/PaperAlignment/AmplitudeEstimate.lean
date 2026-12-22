import PaperAlignment.AmplitudeMixed

/-! The discrepancy of the scalar and tensor terminal tests is of fourth
order. It can be paid from the same thermal remainder, without any
pointwise differentiability assumption on a Fourier multiplier. -/
noncomputable section
namespace Critical.Amplitude
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 760000

open TwoLoop.Return.Difference TwoLoop.Physical Tangent.Match Lifts
variable {f : Grid 4 → ℝ} {i j : Fin 4} {s t g a : ℝ}

/-- A fixed constant, independent of the strip or the noise law. -/
def mixedCost := (1+2*unit)^2 / (Real.exp (-(1/16)*(2*unit)) * (4*unit))

theorem mixedCost_pos : 0 < mixedCost := by
  have hu := zero_lt_one.trans_le unit_range.1
  unfold mixedCost
  positivity

theorem mixed_estimate (he : ∀ k, f (-k) = f k) (hf : AxisSymmetry f)
    (hz : axisRead (project f) = 0) (h : i < j)
    (hs : s ≤ 1) (ht : 0 < t) (ha : Fourth.Thermal.Estimate s f a) :
    |tensor (project f) i j| ≤ t*mixedCost*Fourth.Thermal.limit s t f := by
  have hu := zero_lt_one.trans_le unit_range.1
  have hh := (mul_le_mul_of_nonneg_right (Fourth.Thermal.mono hs (axis i - axis j))
    (abs_nonneg _)).trans (ha.read ht _)
  rw [Fourth.Thermal.damp,frequency_minus h.ne,mixed_remainder he hf hz h,
    abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<4), abs_of_pos hu] at hh
  unfold mixedCost
  rw [← mul_div_assoc,div_mul_eq_mul_div]
  refine (le_div_iff₀ (by positivity)).mpr ?_
  linarith only [hh]

theorem projected_estimate (he : ∀ k, f (-k) = f k) (hf : AxisSymmetry f)
    (hz : axisRead (project f) = 0)
    (hs : s ≤ 1) (ht : 0 < t) (ha : Fourth.Thermal.Estimate s f a)
    (hg : t*mixedCost ≤ g) :
    ‖project f‖ ≤ g*Fourth.Thermal.limit s t f := by
  have h₀ := Fourth.Thermal.limit_nonnegative s ht.le f
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hg h₀)
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (mul_pos ht mixedCost_pos).le h₀)).mpr ?_
  intro k
  let b := indices.symm k
  have hb : Trajectory.Body.index b.1.1 b.1.2 = k := by
    have hu : Trajectory.Body.index b.1.1 b.1.2 = indices b := by
      unfold Trajectory.Body.index
      simp only [min_eq_left b.2,max_eq_right b.2]
      rfl
    exact hu.trans (indices.apply_symm_apply k)
  rw [Real.norm_eq_abs,← hb]
  change |tensor (project f) b.1.1 b.1.2| ≤ _
  rcases b.2.eq_or_lt with h|h
  · rw [h,axis_cancel he hf hz,abs_zero]
    exact mul_nonneg (mul_pos ht mixedCost_pos).le h₀
  exact mixed_estimate he hf hz h hs ht ha

#print axioms projected_estimate
end Critical.Amplitude
