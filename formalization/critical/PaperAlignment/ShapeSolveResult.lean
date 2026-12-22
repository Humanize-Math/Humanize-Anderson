import PaperAlignment.ShapeSolveCompress

/-! Single-cutoff shape speed and pointwise control of the compensated tangent. -/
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

variable {L K B : ℝ}

include d in
theorem start_radius (hA : A ≤ L) : Real.exp (-2*L) ≤ rad 0 := by
  obtain ⟨hl,hu⟩ := d.fit.brackets (Nat.zero_le _)
  rw [d.fit.time_zero] at hl
  have hp := Real.log_pos d.fit.positive
  apply le_trans _ hl
  have hh : 2 ≤ Real.exp L := by
    linarith only [Real.add_one_le_exp L,d.fit.positive,d.fit.low,hA]
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  refine (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [hp,hA]

def Controlled (C K L g : ℝ) (u : Trajectory.Body) : Prop :=
  Real.exp (-6*L)*|u.1| ≤ 1/100 ∧
  L^2*|2*g*u.2.1| ≤ price C K ∧ L*‖u.2.2‖ ≤ price C K ∧
  let v := vector (rad 0) g u
  d.rows.m last v = 0 ∧ d.rows.b last v = 0 ∧ d.rows.z last v = 0 ∧
  ∀ i ≤ last, ∀ t, eLpNorm (d.sample i v t) 128 (d.law i) ≤
    ENNReal.ofReal (4*(1+C)*(g*N^(-1/50:ℝ))*((rad 0)/(rad i))^(1/4:ℝ))

variable [IsProbabilityMeasure μ]

/-- The sensor records signed mass, the zero-mode covariance and the ten signed
kinetic components.  All three vanish exactly at the final face.  The estimates
feed the physical (not scaled) velocity into the very same evaluations. -/
theorem shapedir (hr : Regime C N θ) (hg : 0 < g) (hq : g^2*L ≤ 64)
    (hu : PointRoom N) (hc : 1 ≤ C) (hd : Reading.charge ≤ C)
    (hL : 200 ≤ L) (hA : A ≤ L) (hK : 0 ≤ K) (hB : B ≤ Real.exp L)
    (he : Entry d.rows B (K*(g^2)^2) (K*g^2))
    (hfeed : ∀ a b Y, Centered d.rows B (K*(g^2)^2) (K*g^2) a b Y →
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
    (ha.scalar.trans hB) ha.variance ha.kinetic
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
