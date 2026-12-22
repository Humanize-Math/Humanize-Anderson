import PaperAlignment.ShapeSolveResult

/-! Calibration with a narrower matrix box. This leaves room for the covariance of a kinetic insertion. -/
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

section Narrow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {r : Readings E} {n L K σ : ℝ} {p : Budget}

theorem Entry.direction_small [FiniteDimensional ℝ E]
    (h : Entry r N (K*(p.g^2)^2) (K/200*p.g^2))
    (hstep : ∀ a b H, Centered r N (K*(p.g^2)^2) (K/200*p.g^2) a b H →
      Compression r p (p.g*n^(-1/50:ℝ)) a b H)
    (hn : 1 ≤ n) (hA : p.A^10 ≤ n^(1/200:ℝ))
    (hL : 200 ≤ L) (hs : Real.exp (-2*L) ≤ σ) (hg : p.g^2*L ≤ 64)
    (hK : 0 ≤ K) (hN : N ≤ Real.exp L) :
    ∃ u : Data E, Motion r p n L σ K u := by
  obtain ⟨a,b,H,ha⟩ := h.solve
  obtain ⟨x,hx,_⟩ := (hstep a b H ha).correct ha.mass ha.noise hn hA
  exact ⟨_,hx.motion hn hL hs hg hK (ha.scalar.trans hN) ha.variance (ha.kinetic.trans (mul_le_mul_of_nonneg_right
    (by linarith only [hK] : K/200 ≤ K) (sq_nonneg _)))⟩

end Narrow

namespace Sensor
variable (d : Sensor μ N A θ) {v : Bloc}

open Trajectory.FirstContact RealAxis
open Shield.Method.Vary.Gauge.Shot (sandwich)
open Shield.Method.Vary.Gauge.Board (PointRoom)
local notation "Op" => UnitTorusOperator

variable {L K B : ℝ}

variable [IsProbabilityMeasure μ]

theorem shapedir_small (hr : Regime C N θ) (hg : 0 < g) (hq : g^2*L ≤ 64)
    (hu : PointRoom N) (hc : 1 ≤ C) (hd : Reading.charge ≤ C)
    (hL : 200 ≤ L) (hA : A ≤ L) (hK : 0 ≤ K) (hB : B ≤ Real.exp L)
    (he : Entry d.rows B (K*(g^2)^2) (K/200*g^2))
    (hfeed : ∀ a b Y, Centered d.rows B (K*(g^2)^2) (K/200*g^2) a b Y →
      let hq' := (mul_le_mul_of_nonneg_left (d.fit.low.trans hA) (sq_nonneg g)).trans hq
      let p := (hr.geometry d.fit hg hq').budget hr.ready
      d.Initial p (g*N^(-1/50:ℝ)) a b Y ∧ d.Trials p (g*N^(-1/50:ℝ)) a b Y) :
    ∃ u : Trajectory.Body, d.Controlled C K L g u := by
  have hq' := (mul_le_mul_of_nonneg_left (d.fit.low.trans hA) (sq_nonneg g)).trans hq
  let p := (hr.geometry d.fit hg hq').budget hr.ready
  have hn := zero_lt_one.trans_le hr.ready.large
  have hz : 0 ≤ g*N^(-1/50:ℝ) := by positivity
  obtain ⟨a,b,Y,ha⟩ := he.solve
  obtain ⟨ht,hp⟩ := hfeed a b Y ha
  obtain ⟨h,hf⟩ := compress hr hg hq' hu hc hd hz ht hp
  obtain ⟨x,hx,_⟩ := h.correct ha.mass ha.noise hr.ready.large (hr.geometry d.fit hg hq').small
  have hm := hx.motion hr.ready.large hL (d.start_radius hA) hq hK
    (ha.scalar.trans hB) ha.variance (ha.kinetic.trans (mul_le_mul_of_nonneg_right
      (by linarith only [hK] : K/200 ≤ K) (sq_nonneg _)))
  refine ⟨physical p (rad 0) a b Y x,hm.scalar,hm.variance,hm.matrix,hm.mass,hm.noise,hm.kinetic,?_⟩
  intro i hi t
  change eLpNorm (d.sample i (vector (rad 0) p.g (physical p (rad 0) a b Y x)) t) 128
    (d.law i) ≤ _
  rw [vector_physical p (d.fit.pos (Nat.zero_le _))]
  refine (le_iSup (fun t => eLpNorm (d.sample i (test p a b Y (1,x)) t) 128
    (d.law i)) t).trans ?_
  exact (ENNReal.ofReal_toReal (hf (1,x) i hi)).ge.trans (ENNReal.ofReal_le_ofReal (hx.decay i hi))

end Sensor
end Critical.Tangent.Match.ShapeSolve
