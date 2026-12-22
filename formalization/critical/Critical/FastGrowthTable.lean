import Critical.FastGrowthStep
import Critical.FastGrowthGrid
import Critical.FastTable

noncomputable section
namespace Critical.LinearFlow.Meter.Trace
open Set MeasureTheory Filter Topology PAM4D FixedMass Shield.Alarm.Mass
open scoped FixedMass
local instance fastGrowthTableOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 470000
local notation "I" => Grid 4
variable {s t x y A B : ℝ} {a L : Coordinates.Kinetic}

open Compare
namespace Growth
variable {K q b v d e R g y' z : ℝ}

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {W N σ ε : ℝ} {S : Table Ω} {E F G : ℕ → ℝ} {i : ℕ}

def posted (S : Table Ω) (μ : Measure Ω) (a L : Coordinates.Kinetic)
    (W N A : ℝ) (E : ℕ → ℝ) (i : ℕ) :=
  action μ (S.d i) (S.t i) (S.time i) (S.time (i+1)) a L (S.P i) (W/N) A (E i)

def balance (E F G : ℕ → ℝ) (i : ℕ) := debit (E i) (F i) (G i)

def excess (S : Table Ω) (μ : Measure Ω) (a L : Coordinates.Kinetic)
    (W N : ℝ) (i : ℕ) := 1/N + |(S.data μ a L W N).v i|

structure Geometry (S : Table Ω) (a L : Coordinates.Kinetic) (N R : ℝ) : Prop where
  positive : 0 < N
  small : 1/N ≤ R
  bounded : R ≤ 1
  edge : radiusTime (S.time S.n) ≤ 1/8
  size : Real.sqrt (radiusTime (S.time S.n))+‖a‖ ≤ R
  step : ∀ i < S.n, S.duration i ≤ 1
  direction : ‖L‖ ≤ 1

structure Account (S : Table Ω) (μ : Measure Ω) (a L : Coordinates.Kinetic)
    (W N K R A ε : ℝ) (E F G : ℕ → ℝ) : Prop where
  near : Near A
  valid : S.Valid a
  mesh : Geometry S a L N R
  bounds : S.Window μ a L W N K
  test : ∀ i < S.n, Remainder μ (S.d i) (S.t i) (S.t (i+1))
    (S.time i) (S.time (i+1)) a L (S.P i) (W/N) (E i)
  paid : ∑ i ∈ Finset.range S.n, balance E F G i ≤ K/N*ε/2
  small : ε ≤ 1

namespace Account
variable (h : Account S μ a L W N K R A ε E F G)
include h

theorem clip (hi : i < S.n) :
    Clip K (1/N) (primary μ (S.d i) (S.t i) a) (leading a) (leadingMark a L)
      (S.time i) (S.time (i+1)) R a L := by
  have hw := h.bounds
  have hv := h.valid
  have hm := h.mesh
  refine ⟨⟨one_div_pos.mpr hm.positive,leading_positive hw.small,hw.large,hw.rate,
    hw.derivative,hw.positive i hi.le,?_,sub_nonneg.mpr (hv.order (Nat.le_succ i)),
    hm.step i hi⟩,hm.direction,?_,hm.small,hm.bounded⟩
  · rw [← mul_div_assoc,mul_one]
    exact (le_mul_of_one_le_left (hw.positive i hi.le).le (show (1:ℝ) ≤ 2 by norm_num)).trans
      (hw.upper i hi)
  exact (add_le_add_right (Real.sqrt_le_sqrt (radius_order (hv.order hi))) _).trans hm.size

variable [IsProbabilityMeasure μ]

theorem connected (i : ℕ) (hi : i < S.n) :
    Contractions μ (S.d i) (S.t i) (S.t (i+1)) a L (S.P i) (W/N) (S.duration i)
      (posted S μ a L W N A E i) := by
  obtain ⟨_,hs⟩ := h.valid.start i hi.le
  obtain ⟨_,ht⟩ := h.valid.stop i hi
  exact (h.test i hi).bound hs.origin ht (h.valid.marked i hi.le)
    (h.valid.order (Nat.le_succ i)) ((radius_order (h.valid.order hi)).trans h.mesh.edge)
      h.bounds.small h.near

variable (f : S.Intervals μ a L W N (posted S μ a L W N A E) F G)
include f

omit [IsProbabilityMeasure μ] in
theorem charged (i : ℕ) (hi : i < S.n) : 0 ≤ balance E F G i := by
  have he : 0 ≤ E i := by simpa using h.test i hi ∅
  have hf := (f.activated i hi).large
  have hg := (f.activated i hi).small
  unfold balance debit
  positivity

theorem change (i : ℕ) (hi : i < S.n) :
    excess S μ a L W N (i+1) ≤ excess S μ a L W N i *
      (1+rise A K*(1/N)*(S.time (i+1)-S.time i)) + balance E F G i := by
  obtain ⟨_,hs⟩ := h.valid.start i hi.le
  obtain ⟨_,ht⟩ := h.valid.stop i hi
  obtain ⟨_,hu⟩ := h.valid.start (i+1) hi
  exact advance_step hs.origin ht hu.origin (h.valid.marked i hi.le)
    (h.valid.marked _ hi) h.near (h.clip hi) (f.connected i hi) (f.activated i hi)

end Account
end Growth
end Critical.LinearFlow.Meter.Trace
