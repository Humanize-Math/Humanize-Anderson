import Critical.FastClampRows

noncomputable section
namespace Critical.LinearFlow.Meter.Trace
open Set MeasureTheory Filter Topology PAM4D FixedMass Shield.Alarm.Mass
open scoped FixedMass
local instance fastClampTableOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 470000
local notation "I" => Grid 4
variable {s t x y A B : ℝ} {a L : Coordinates.Kinetic}

open Compare
namespace Growth
variable {K q b v d e R g y' z : ℝ}

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {W N σ ε : ℝ} {S : Table Ω} {E F G : ℕ → ℝ} {i : ℕ}

structure Cap (S : Table Ω) (μ : Measure Ω) (a L : Coordinates.Kinetic)
    (W N K R A ε : ℝ) (E F G : ℕ → ℝ) : Prop where
  near : Near A
  valid : S.Valid a
  mesh : Geometry S a L N R
  test : ∀ i < S.n, Remainder μ (S.d i) (S.t i) (S.t (i+1))
    (S.time i) (S.time (i+1)) a L (S.P i) (W/N) (E i)
  paid : ∑ i ∈ Finset.range S.n, balance E F G i ≤ K/N*ε/2
  small : K^2*ε ≤ 1/2
  large : 1 ≤ K
  cap : K^2 ≤ N
  wire : wireCost none*R ≤ 8*target none
  base : ‖a‖ ≤ radius
  rate : leading a ≤ K
  inverse : 1/leading a ≤ K
  derivative : |leadingMark a L| ≤ K
  duration : S.time S.n - S.time 0 ≤ K*N
  start : 2/K ≤ N*(S.data μ a L W N).b 0
  stop : N*(S.data μ a L W N).b S.n ≤ K/4
  initial : |N*(S.data μ a L W N).v 0| ≤ K

namespace Cap
variable [IsProbabilityMeasure μ] (h : Cap S μ a L W N K R A ε E F G)
include h

theorem connected (i : ℕ) (hi : i < S.n) :
    Contractions μ (S.d i) (S.t i) (S.t (i+1)) a L (S.P i) (W/N) (S.duration i)
      (posted S μ a L W N A E i) := by
  obtain ⟨_,hs⟩ := h.valid.start i hi.le
  obtain ⟨_,ht⟩ := h.valid.stop i hi
  exact (h.test i hi).bound hs.origin ht (h.valid.marked i hi.le)
    (h.valid.order (Nat.le_succ i)) ((radius_order (h.valid.order hi)).trans h.mesh.edge)
      h.base h.near

variable (f : S.Intervals μ a L W N (posted S μ a L W N A E) F G)
include f

theorem controls (i : ℕ) (hi : i ≤ S.n) :
    0 < (S.data μ a L W N).b i ∧ 1/(S.data μ a L W N).b i ≤ K*N ∧
      2*(S.data μ a L W N).b i ≤ K/N := by
  refine scalar_strip h.large h.mesh.positive h.small ?_ ?_ h.paid h.start h.stop hi
  · intro j hj
    have he : 0 ≤ E j := by simpa using h.test j hj ∅
    have hf := (f.activated j hj).large
    have hg := (f.activated j hj).small
    unfold balance debit
    positivity
  intro j hj
  obtain ⟨_,hs⟩ := h.valid.start j hj.le
  obtain ⟨_,ht⟩ := h.valid.stop j hj
  obtain ⟨_,hu⟩ := h.valid.start (j+1) hj
  have hh := radius_order (h.valid.order hj)
  have he := (Real.sqrt_le_sqrt hh).trans
    ((le_add_of_nonneg_right (norm_nonneg _)).trans h.mesh.size)
  exact unmarked_step (h.test j hj) hs.origin ht hu.origin (h.valid.marked j hj.le)
    (h.valid.marked _ hj) (h.valid.order (Nat.le_succ j)) (hh.trans h.mesh.edge)
    ((mul_le_mul_of_nonneg_left he (wireCost_nonneg none)).trans h.wire) (f.activated j hj)

theorem window : S.Window μ a L W N K := by
  have hN := h.mesh.positive
  refine ⟨h.base,h.large,h.rate,h.inverse,h.derivative,fun j hj => (h.controls f j hj).1,
    fun j hj => (h.controls f j hj).2.1,fun j hj => (h.controls f j hj.le).2.2,?_,
    h.duration,?_⟩
  · intro j hj
    obtain ⟨hp,_,hh⟩ := h.controls f j hj.le
    have hk := zero_lt_one.trans_le h.large
    refine le_trans (mul_le_of_le_one_right (mul_pos (leading_positive h.base) hp).le
      (h.mesh.step j hj)) ?_
    have he := mul_le_mul h.rate hh (by positivity) hk.le
    rw [←mul_div_assoc] at he
    have hu := (div_le_one hN).mpr (show K*K ≤ N by rw [←sq]; exact h.cap)
    linarith only [he,hu]
  rw [le_div_iff₀ hN,mul_comm]
  simpa only [abs_mul,abs_of_pos hN] using h.initial

end Cap
end Growth
end Critical.LinearFlow.Meter.Trace
