import Critical.TransitArcClockRows
import Critical.TransitArcClockStep

noncomputable section
namespace Critical.LinearFlow.Meter.Trace
open Set MeasureTheory Filter Topology PAM4D FixedMass Shield.Alarm.Mass
open scoped FixedMass
local instance arcClockTableInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 210000
local notation "I" => Grid 4
variable {s t x y A B : ℝ} {a L : Coordinates.Kinetic}

open Compare
namespace Growth
variable {K q b v d e R g y' z : ℝ}

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {W N σ ε : ℝ} {S : Table Ω} {E F G : ℕ → ℝ} {i : ℕ}


variable {U V c : ℝ} {D : ℕ → ℝ}
  [IsProbabilityMeasure μ]

theorem reciprocal_table (hv : S.Valid a) (hm : Geometry S a L N R)
    (htest : ∀ i < S.n, Remainder μ (S.d i) (S.t i) (S.t (i+1))
      (S.time i) (S.time (i+1)) a L (S.P i) (W/N) (E i))
    (hf : S.Intervals μ a L W N D F G) (hwire : wireCost none*R ≤ 8*target none)
    (hc : 8*target none + wireCost none*R ≤ c) (hc₀ : 0 ≤ c)
    (ha : (∑ i ∈ Finset.range S.n, balance E F G i) < (S.data μ a L W N).b 0)
    (hb : (S.data μ a L W N).b 0 + (∑ i ∈ Finset.range S.n, balance E F G i) ≤ V)
    (hU : 0 < U)
    (hV : 1/U ≤ 1/V-c*(S.time S.n-S.time 0)) :
    (S.data μ a L W N).b 0 - (∑ i ∈ Finset.range S.n, balance E F G i) ≤
      (S.data μ a L W N).b S.n ∧ (S.data μ a L W N).b S.n ≤ U := by
  refine reciprocal_rows hv.order hc₀ ?_ ?_ ?_ ha hb hU hV
  · intro j hj
    have he : 0 ≤ E j := by simpa using htest j hj ∅
    have h₁ := (hf.activated j hj).large
    have h₂ := (hf.activated j hj).small
    unfold balance debit
    positivity
  all_goals
    intro j hj
    obtain ⟨_,hs⟩ := hv.start j hj.le
    obtain ⟨_,ht⟩ := hv.stop j hj
    obtain ⟨_,hu⟩ := hv.start (j+1) hj
    have hh := radius_order (hv.order hj)
    have he := (Real.sqrt_le_sqrt hh).trans
      ((le_add_of_nonneg_right (norm_nonneg _)).trans hm.size)
    have h₃ := mul_le_mul_of_nonneg_left he (wireCost_nonneg none)
  · exact unmarked_step (htest j hj) hs.origin ht hu.origin (hv.marked j hj.le)
      (hv.marked _ hj) (hv.order (Nat.le_succ j)) (hh.trans hm.edge)
      (h₃.trans hwire) (hf.activated j hj)
  · exact clock_upper_step (htest j hj) hs.origin ht hu.origin (hv.marked j hj.le)
      (hv.marked _ hj) (hv.order (Nat.le_succ j)) (hh.trans hm.edge)
      ((add_le_add_left h₃ _).trans hc) (hf.activated j hj)

end Growth
end Critical.LinearFlow.Meter.Trace
