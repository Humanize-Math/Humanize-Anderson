import Critical.FastColumnCumulants

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance arcScalarBoxesSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}

open Shield.Alarm.Mass
variable {L : Coordinates.Kinetic} {σ H N W A B D : ℝ} {P : Ω → Op}
  {μ : Measure Ω} [IsProbabilityMeasure μ]

local instance arcScalarBoxesOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {F G : Ω → E₀} {X : Ω → ℝ} {w : I → ℝ}

open TwoLoop.Return.Difference
variable {i j : Fin 4} {R : ℝ}

variable {ε ξ : ℝ}

variable {b v : ℝ}

structure ScalarFinish (μ : Measure Ω) (d : Modes.Sample Ω) (t : ℝ) (a L : Coordinates.Kinetic)
    (P : Ω → Op) (W N b v ε H : ℝ) : Prop where
  observed : (reading μ N t d a).1 = N*b
  mean : ∀ i j, |cosine (Meter.mean μ (ordinary d t a)) i j| ≤ ε/2
  drift : |(measuredShift μ N t a d P a).1 - W*v| ≤ ε*(W/N)
  marked : ∀ i j, |cosine (Meter.mean μ (tangentEntry d t a P a) +
      metricSymbol ((W/N) • L)) i j| ≤ ε*(W/N)/2
  capacity : |N*v| ≤ H
  direction : ‖L‖ ≤ H

namespace ScalarFinish
variable (h : ScalarFinish μ d t a L P W N b v ε H)
include h

omit [IsProbabilityMeasure μ] in
theorem close (hu : reading μ N t d a ∈ box D) (hx : ‖a‖ ≤ radius) :
    Close (reading μ N t d a) (measuredShift μ N t a d P a) a L b v W N D ε H := by
  have he := h.observed
  refine ⟨hu,?_,?_,?_,h.drift,?_,h.capacity,h.direction⟩
  · rw [← he]
    exact ⟨hu.1,Metric.mem_closedBall.mpr (by rw [dist_zero_right];exact hx)⟩
  · rw [he,sub_self,abs_zero]
    linarith only [(abs_nonneg _).trans (h.mean 0 0)]
  · rw [reading,raw,add_sub_cancel_left]
    exact ten_bound _ h.mean
  have hf := ten_bound _ h.marked
  rw [ten_add,cancels,← sub_eq_add_neg] at hf
  exact hf

omit [IsProbabilityMeasure μ] in
theorem projected (hn : 0 < N) (hw : 0 < W)
    (hH : H+ε ≤ R*N^ξ) :
    |2*cov μ (ordinary d t a 0) (tangentEntry d t a P a 0)| ≤ baseCost R N ξ W/N := by
  have he := h.drift
  change |N*Moment.drift μ (ordinary d t a 0) (tangentEntry d t a P a 0) -
    W*v| ≤ _ at he
  rw [drift_eq] at he
  have hh : |v| ≤ H/N := by
    have hh := h.capacity
    rw [abs_mul,abs_of_pos hn,mul_comm] at hh
    exact (le_div_iff₀ hn).mpr hh
  have hd := mul_le_mul_of_nonneg_left hh hw.le
  have hu : |W*v| ≤ W*(H/N) := by
    rw [abs_mul,abs_of_pos hw]
    exact hd
  rw [le_div_iff₀ hn,mul_comm]
  rw [show N*|2*cov μ (ordinary d t a 0) (tangentEntry d t a P a 0)| =
      |N*(2*cov μ (ordinary d t a 0) (tangentEntry d t a P a 0))| by
    rw [abs_mul N,abs_of_pos hn]]
  have hg (x y : ℝ) : |x| ≤ |x-y|+|y| := by
    simpa only [sub_add_cancel] using abs_add_le (x-y) y
  refine (hg _ (W*v)).trans ?_
  unfold baseCost
  have hb := mul_le_mul_of_nonneg_right hH (div_pos hw hn).le
  exact (add_le_add he hu).trans ((le_of_eq (by ring)).trans hb)

omit [IsProbabilityMeasure μ] in
theorem initial (hn : 0 < N) (hw : 0 < W) (hH : ε+1024*H ≤ R*N^ξ) (i j : Fin 4) :
    |cosine (Meter.mean μ (tangentEntry d t a P a)) i j| ≤ baseCost R N ξ W/2 := by
  let Q := metricSymbol ((W/N) • L)
  let T := Meter.mean μ (tangentEntry d t a P a)
  have hc : cosine T i j = cosine (T+Q) i j - cosine Q i j := by
    simp only [cosine,Pi.add_apply]
    ring
  have he : |cosine Q i j| ≤ 512*((W/N)*H) := by
    refine (metric_cosine _ i j).trans ?_
    rw [norm_smul,Real.norm_of_nonneg (div_pos hw hn).le]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h.direction
      (div_pos hw hn).le) (by norm_num)
  change |cosine T i j| ≤ _
  rw [hc]
  refine ((abs_sub _ _).trans (add_le_add (show |cosine (T+Q) i j| ≤ _ from h.marked i j)
    he)).trans ?_
  unfold baseCost
  linarith only [mul_le_mul_of_nonneg_right hH (div_pos hw hn).le]

end ScalarFinish
end Critical.LinearFlow.Meter
