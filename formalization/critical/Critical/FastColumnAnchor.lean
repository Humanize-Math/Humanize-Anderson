import Critical.FastColumnWindow

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance fastColumnAnchorSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}

open Shield.Alarm.Mass
variable {L : Coordinates.Kinetic} {σ H N W A B D : ℝ} {P : Ω → Op}
  {μ : Measure Ω} [IsProbabilityMeasure μ]

local instance fastColumnAnchorOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {F G : Ω → E₀} {X : Ω → ℝ} {w : I → ℝ}

open TwoLoop.Return.Difference
variable {i j : Fin 4} {R : ℝ}

variable {ε ξ : ℝ}

theorem BandBounds.compare (h : BandBounds μ d t a P N A B)
    (g : Safe d t a M) (p : Mark P) (hn : 0 < N) (ha : shellConstant*A ≤ D*N^ξ) :
    ‖reading μ N t d 0 - reading μ N t d a‖ ≤ firstCost D N ξ a := by
  let r := g.measurements p
  have hc := variance_bound μ (r.ordinary 0) (r.metric 0)
    (fun s hs => r.step s hs 0) (B := firstCost D N ξ a/N) (by
      intro s hs
      rw [first_zero,cov_swap,cov_neg,mul_neg,abs_neg]
      exact h.covariance g p hn ha hs)
  have he := kinetic_change (N := N) μ r.ordinary r.metric r.step
    (a := a) (B := firstCost D N ξ a) (by
      intro s hs
      have hh := cancels_mean (μ := μ) (a := a) (f := remainder a (free t a)
        (fun s => ordinary d t (line a s)) (energy d t a) s)
        (fun j => (r.metric j).int (Ioo_subset_Icc_self hs))
      unfold reference
      rw [hh]
      exact ten_bound _ (h.kinetic g ha hs))
  simp only [line,sub_self,zero_smul,sub_zero,one_smul] at hc he
  rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub]
  refine max_le ?_ he
  rw [reading,reading,raw,raw,← mul_sub,Real.norm_eq_abs,abs_mul,abs_of_pos hn,mul_comm]
  exact (le_div_iff₀ hn).mp hc

theorem box_of_gap {u v : Fast} {C : ℝ} (h : ‖u-v‖ ≤ C)
    (hl : 1/D+C ≤ v.1) (hh : v.1+C ≤ D)
    (hk : ‖v.2‖ + C ≤ radius) : u ∈ box D := by
  rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,max_le_iff] at h
  refine ⟨⟨?_,?_⟩,Metric.mem_closedBall.mpr ?_⟩
  · linarith only [hl,(abs_le.mp h.1).1]
  · linarith only [hh,(abs_le.mp h.1).2]
  rw [dist_zero_right]
  have he := norm_add_le (u.2-v.2) v.2
  rw [sub_add_cancel] at he
  linarith only [he,h.2,hk]

theorem metric_cosine (a : Coordinates.Kinetic) (i j : Fin 4) :
    |cosine (metricSymbol a) i j| ≤ 512*‖a‖ := by
  have he := direction_cost (-a) i j
  rw [neg_neg,norm_neg] at he
  rw [cosine,symbol_zero,symbol_even,add_self_div_two,zero_sub,abs_div,abs_neg,
    abs_of_pos (zero_lt_one.trans_le unit_range.1)]
  exact (div_le_self (abs_nonneg _) unit_range.1).trans he

namespace Finish
variable (h : Finish μ d t a L P W N D ε H)
include h

theorem projected (g : Safe d t a M) (p : Mark P) (hn : 0 < N) (hw : 0 < W)
    (hH : H+ε ≤ R*N^ξ) :
    |2*cov μ (ordinary d t a 0) (tangentEntry d t a P a 0)| ≤ baseCost R N ξ W/N := by
  have he := (h.close g hw p).drift
  change |N*Moment.drift μ (ordinary d t a 0) (tangentEntry d t a P a 0) -
    W*velocity μ d t a L P (W/N)| ≤ _ at he
  rw [drift_eq] at he
  have hh : |velocity μ d t a L P (W/N)| ≤ H/N := by
    have hh := h.capacity
    rw [abs_mul,abs_of_pos hn,mul_comm] at hh
    exact (le_div_iff₀ hn).mpr hh
  have hd := mul_le_mul_of_nonneg_left hh hw.le
  have hu : |W*velocity μ d t a L P (W/N)| ≤ W*(H/N) := by
    rw [abs_mul,abs_of_pos hw]
    exact hd
  rw [le_div_iff₀ hn,mul_comm]
  rw [show N*|2*cov μ (ordinary d t a 0) (tangentEntry d t a P a 0)| =
      |N*(2*cov μ (ordinary d t a 0) (tangentEntry d t a P a 0))| by
    rw [abs_mul N,abs_of_pos hn]]
  have hg (x y : ℝ) : |x| ≤ |x-y|+|y| := by
    simpa only [sub_add_cancel] using abs_add_le (x-y) y
  refine (hg _ (W*velocity μ d t a L P (W/N))).trans ?_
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

end Finish
end Critical.LinearFlow.Meter

