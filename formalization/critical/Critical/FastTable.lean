import Critical.FastFluxStep

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance fastfluxstepundefinedSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}

open Shield.Alarm.Mass
variable {L : Coordinates.Kinetic} {σ H N W A B D : ℝ} {P : Ω → Op}
  {μ : Measure Ω} [IsProbabilityMeasure μ]

open Compare
variable {K ε : ℝ} {w y : Fast} {J C : ℝ}

structure Table (Ω : Type) [MeasurableSpace Ω] where
  n : ℕ
  time : ℕ → ℝ
  t : ℕ → ℝ
  d : ℕ → Modes.Sample Ω
  P : ℕ → Ω → Op

namespace Table
variable (b : Table Ω)

def data (μ : Measure Ω) (a L : Coordinates.Kinetic) (W N : ℝ) : Compare.Data where
  n := b.n
  time := b.time
  b j := primary μ (b.d j) (b.t j) a
  v j := velocity μ (b.d j) (b.t j) a L (b.P j) (W/N)
  q := 1/N
  d := leading a
  e := leadingMark a L

structure Valid (a : Coordinates.Kinetic) : Prop where
  order : Monotone b.time
  marked : ∀ j ≤ b.n, Mark (b.P j)
  start : ∀ j ≤ b.n, ∃ M, Safe (b.d j) (b.t j) a M
  stop : ∀ j < b.n, ∃ M, Secure (b.d j) (b.t (j+1)) a M

def duration (j : ℕ) := b.time (j+1)-b.time j

structure Intervals (μ : Measure Ω) (a L : Coordinates.Kinetic) (W N : ℝ)
    (E A B : ℕ → ℝ) : Prop where
  connected : ∀ j < b.n, Contractions μ (b.d j) (b.t j) (b.t (j+1)) a L (b.P j)
    (W/N) (b.duration j) (E j)
  activated : ∀ j < b.n, Insertion μ (b.d j) (b.d (j+1)) (b.t (j+1)) a L
    (changeScreen (b.d j) (b.t j) (b.t (j+1)) a (b.P j)) (b.P (j+1))
    (W/N) (A j) (B j)

def total (μ : Measure Ω) (a L : Coordinates.Kinetic) (W N : ℝ) (E A B : ℕ → ℝ) :=
  ∑ j ∈ Finset.range b.n, bill μ (b.d j) (b.t j) a L (b.P j)
    (W/N) (b.duration j) (E j) (A j) (B j)

/-- Discrete, unscaled measurements made at the actual grid points. -/
structure Window (μ : Measure Ω) (a L : Coordinates.Kinetic) (W N K : ℝ) : Prop where
  small : ‖a‖ ≤ radius
  large : 1 ≤ K
  rate : leading a ≤ K
  inverse : 1/leading a ≤ K
  derivative : |leadingMark a L| ≤ K
  positive : ∀ j ≤ b.n, 0 < (b.data μ a L W N).b j
  lower : ∀ j ≤ b.n, 1/(b.data μ a L W N).b j ≤ K*N
  upper : ∀ j < b.n, 2*(b.data μ a L W N).b j ≤ K/N
  short : ∀ j < b.n, leading a*(b.data μ a L W N).b j*b.duration j ≤ 1/2
  duration : b.time b.n - b.time 0 ≤ K*N
  initial : |(b.data μ a L W N).v 0| ≤ K/N

variable {b} {E F G : ℕ → ℝ}

theorem Intervals.bounds (h : Intervals b μ a L W N E F G)
    (hv : Valid b a) (hn : 0 < N) (g : Window b μ a L W N K)
    (ht : b.total μ a L W N E F G ≤ K/N*ε) :
    (b.data μ a L W N).Test K N ε := by
  refine ⟨one_div_pos.mpr hn,leading_positive g.small,g.large,g.rate,g.inverse,g.derivative,
    fun j _ => hv.order (Nat.le_succ j),g.positive,?_,?_,g.short,?_,?_,?_,?_⟩
  · intro j hj
    change 1/(b.data μ a L W N).b j ≤ K/(1/N)
    rw [div_div_eq_mul_div,div_one]
    exact g.lower j hj
  · intro j hj
    change 2*(b.data μ a L W N).b j ≤ K*(1/N)
    simpa only [one_mul,div_eq_mul_inv] using g.upper j hj
  · change 1/N*(b.time b.n-b.time 0) ≤ K
    rw [one_div,inv_mul_eq_div,div_le_iff₀ hn]
    exact g.duration
  · change |(b.data μ a L W N).v 0| ≤ K*(1/N)
    simpa only [one_mul,div_eq_mul_inv] using g.initial
  · change (∑ j ∈ Finset.range b.n, (b.data μ a L W N).cost j) ≤ K*(1/N)*ε
    rw [← mul_div_assoc,mul_one]
    refine le_trans (Finset.sum_le_sum ?_) ht
    intro j hj
    have hi := Finset.mem_range.mp hj
    obtain ⟨_,hs⟩ := hv.start j hi.le
    obtain ⟨_,hu⟩ := hv.stop j hi
    obtain ⟨_,hr⟩ := hv.start (j+1) hi
    exact one_step hs.origin hu hr.origin (hv.marked j hi.le) (hv.marked (j+1) hi)
      (leading_positive g.small) (g.positive j hi.le) (hv.order (Nat.le_succ j))
      (g.short j hi) (h.connected j hi) (h.activated j hi)
  · change 1/(1/N) ≤ K*N
    rw [one_div,one_div,inv_inv]
    exact le_mul_of_one_le_left hn.le g.large

end Table
end Critical.LinearFlow.Meter

