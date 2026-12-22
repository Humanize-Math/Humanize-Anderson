import PaperAlignment.ShapeSolveStep

/-! Delivery of the six one-block inequalities from Fourier and physical measurements. -/
noncomputable section
namespace Critical.Tangent.Match.ShapeSolve
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open Radii TwoLoop.Return.Difference
open Lifts (MatrixData)
open scoped ENNReal FixedMass
set_option maxHeartbeats 670000

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {N A C θ g H a b : ℝ} {j : ℕ}
local notation "Bloc" => Velocity MatrixData
local notation "PT" => UnitTorus × UnitTorus
local notation "rad" => Tangent.Radii.radius N A θ
local notation "last" => Tangent.Radii.count N A θ

namespace Sensor
variable (d : Sensor μ N A θ) {v : Bloc}

open Trajectory.FirstContact RealAxis
open Shield.Method.Vary.Gauge.Shot (sandwich)
open Shield.Method.Vary.Gauge.Board (PointRoom)
local notation "Op" => UnitTorusOperator

variable {p : Budget} {M : ℝ} {Y : MatrixData}

/-- The initial tests are imposed only after jointly centering the twelve rows.
The point bound is on the extended norm, the cubic bound on each frequency. -/
structure Initial (p : Budget) (M a b : ℝ) (Y : MatrixData) : Prop where
  partials : Partials (d.rows.m 0) (d.rows.b 0) p.C p.g p.ε
  point : ∀ x t, eLpNorm (d.sample 0 (test p a b Y x) t) 128 (d.law 0) ≤
    ENNReal.ofReal (p.C * Readings.size M x)
  mean : ∀ x, let v := test p a b Y x
    ‖project (d.symbol 0 v) - x.2.2.2‖ + d.rows.F 0 v ≤
      p.A*p.g*(|x.1| * M) + p.ε*expense x.2.1 x.2.2.1 ‖x.2.2.2‖
  cubic : ∀ x, Cubic.Price (rad 0 ^ 2) (p.A*p.g^3 * Readings.size M x)
    (Cubic.third μ (d.slots 0 (test p a b Y x)))

def Trials (p : Budget) (M a b : ℝ) (Y : MatrixData) :=
  ∀ x, let v := test p a b Y x
    ∀ j < p.J, let h := p.W j*(Readings.size M x + peak p (d.rows.series v))
      d.Mean v j p.g h ∧ d.Third v j p.g h ∧ ∃ q : d.Pair v j, q.Paid p.g h

theorem size_nn (x : Bloc) (hz : 0 ≤ M) : 0 ≤ Readings.size M x :=
  add_nonneg (mul_nonneg (abs_nonneg _) hz) (expense_nonneg _ _ _)

theorem weight_nn (p : Budget) (x v : Bloc) (hz : 0 ≤ M) (hj : j ≤ p.J) :
    0 ≤ p.W j*(Readings.size M x + peak p (d.rows.series v)) := by
  have hh := Blocks.le_peak (p := p) (s := d.rows.series v) 0 (Nat.zero_le _)
  rw [p.origin,mul_one] at hh
  have hp := (d.nonnegative v 0 (Nat.zero_le _)).1.trans hh
  exact mul_nonneg (p.weight j hj).le (add_nonneg (size_nn x hz) hp)

variable {d} [IsProbabilityMeasure μ]

theorem compress (hr : Regime C N θ) (hg : 0 < g) (hq : g^2*N ≤ 64)
    (hu : PointRoom N) (hc : 1 ≤ C) (hd : Reading.charge ≤ C)
    (hz : 0 ≤ M) :
    let p := (hr.geometry d.fit hg hq).budget hr.ready
    d.Initial p M a b Y → d.Trials p M a b Y →
    Compression d.rows p M a b Y ∧
      ∀ x, ∀ i ≤ p.J, d.depth i (test p a b Y x) ≠ ⊤ := by
  intro p h₀ h
  have aux (x : Bloc) (i : ℕ) (hi : i < p.J)
      (hv : d.ValidThird (test p a b Y x) i) :
      let v := test p a b Y x
      d.ValidThird v (i+1) ∧ d.depth (i+1) v ≠ ⊤ ∧
        d.rows.Step p v (p.W i*(Readings.size M x + peak p (d.rows.series v))) i := by
    obtain ⟨hm,ht,hp⟩ := h x i hi
    exact step hi hr hg hq (d.weight_nn p x _ hz hi.le) hu hc hd hm ht hp hv
  have valid (x : Bloc) (i : ℕ) (hi : i ≤ p.J) :
      d.ValidThird (test p a b Y x) i ∧ d.depth i (test p a b Y x) ≠ ⊤ := by
    induction i with
    | zero =>
      exact ⟨(h₀.cubic x).sharp,ne_of_lt (lt_of_le_of_lt (iSup_le (h₀.point x))
        ENNReal.ofReal_lt_top)⟩
    | succ i ih =>
      have ho := aux x i hi (ih (Nat.le_of_succ_le hi)).1
      exact ⟨ho.1,ho.2.1⟩
  refine ⟨⟨hz,h₀.partials,?_,h₀.mean,fun x => (h₀.cubic x).upper,d.nonnegative,?_⟩,
    fun x i hi => (valid x i hi).2⟩
  · intro x
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg p.constant (size_nn x hz))
      (iSup_le (h₀.point x))
  intro x v i hi
  exact (aux x i hi (valid x i hi.le).1).2.2

end Sensor
end Critical.Tangent.Match.ShapeSolve
