import PaperAlignment.VaryEndpointWalk
import Critical.RollingBatch

/-! Move an arbitrary surviving initial mass through all the caps.
Only the standard single-strip estimates are used in each step. -/
noncomputable section
namespace Critical.Shield.Method.Vary.MatrixStart
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance endpointMotionFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 660000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath Shooting

open Trajectory (Rules)
open Reset (IncomingFacts)
variable {f : VaryEndpoint.Frame} {b : MassBox φ}
  {A H R : ℝ} {k n : ℕ} {r : Rules}

structure Estimates (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R A H N : ℝ) (r : Rules) : Prop where
  ready : StripReady β H N r
  tube : Tube W φ m B J R N
  gain : Gain W φ m B J R A N r
  incoming : IncomingFacts W φ m B J R N
  mean : ObservesMean W φ m B J R N r
  pair : TwoPoint W φ m B J R N r

def atOrigin (f : VaryEndpoint.Frame) :=
  couplingClock (VaryEndpoint.clock f.i f.G) - f.i.length

namespace Walk
variable (p : Walk W m B f b k)

structure Control (J A H : ℝ) (r : Rules) : Prop where
  follows : p.run.Follows r
  begins : Begins p.start m B J
  measured : p.start.Measured m B J A
  first : Crossing b.B p.start.F (b.ends f.i)
  length : 1 ≤ f.i.length
  last : k < f.i.last
  wide : 6*b.B ≤ A
  size : 40 ≤ b.B
  beta : 2*β ≤ 1
  rate : r.c ≤ β/60
  scale : 30/β ≤ Critical.scale k
  clock : |atOrigin f| ≤ H
  matrix : matrixCube f.G (4*r.accumulated / f.i.length)
  radial : Vary.Control W φ m 2 B J b.B A k
  tests : ∀ n < f.i.last+1-k,
    Estimates W φ m B J b.B A H (f.i.stopLength (n+1)) r

def Stem (J A : ℝ) (r : Rules) (n : ℕ) (z : ℝ) : Prop :=
  Balanced (atOrigin f) r.accumulated r.δ (f.i.stopLength n) (f.i.stopLength n) (p.state n z) ∧
  ∃ s : Gauge W φ m B (f.i.stopLength n), Depart s (p.state n z) J b.B (-β*f.i.stopLength n)
    ((p.plan A).F n z) (s.sample (p.state n z)).r.k

variable {p} (h : p.Control J A H r)
include h

theorem Control.land (hn : n < f.i.last+1-k) {z : ℝ} (hs : p.Stem J A r n z) :
    Balanced (atOrigin f) r.accumulated r.δ (f.i.stopLength (n+1))
      (f.i.stopLength (n+1)) (p.state (n+1) z) ∧
    Trajectory.Body.Safe β J (f.i.stopLength (n+1)) (p.state (n+1) z) ∧
    Nonempty (Transfer (p.obs n z) P b.B A ((p.plan A).F n z) (-β*f.i.stopLength n)) := by
  obtain ⟨ha,s,hs⟩ := hs
  have he := f.i.stop_separation h.length (show n ≤ f.i.last by omega)
  have hp := (p.run.gauge n hn).pos
  have hw := h.tests n hn
  have hf := h.follows n hn
  obtain ⟨F,hF⟩ := hw.mean.signals hw.tube hf hw.incoming h.beta he.2 h.size h.rate hs
    (hw.pair he.1 he.2 _ hf s _ _ hs)
  have hlt : f.i.stopLength (n+1) < f.i.stopLength n := by linarith only [he.1,hp]
  have hh := hF.tests hw.tube hf h.beta he.2 hlt (p.run.gauge n hn)
  have hd := hh.arrive hw.ready hf he.1 he.2 h.clock ha hw.gain
    (mul_lt_mul_of_neg_left hlt (neg_neg_of_pos q.beta))
  have ho : p.obs n z = (p.run.gauge n hn).sample (p.state (n+1) z) :=
    congrFun (p.at_step hn) z
  rw [ho,p.next hn]
  exact hd

theorem Control.retained (hn : n < f.i.last+1-k) {z : ℝ} (hs : p.Stem J A r n z) :
    AdmissibleRecord W φ q m 2 B J (p.obs n z) ∧ RadialBound (p.obs n z) P b.B A := by
  have hv := (h.land hn hs).2.1
  have he : AdmissibleRecord W φ q m 2 B J (p.obs n z) := by
    rw [p.at_step hn]
    exact (p.run.gauge n hn).valid hv
  exact ⟨he,h.radial _ ((f.i.stop_lower h.length h.last hn).trans_eq (p.times hn _).symm) he⟩

theorem Control.stem (hn : n ≤ f.i.last+1-k) {z : ℝ} (hz : z ∈ points (b.ends f.i))
    (hv : ∀ l ≤ n, |(p.plan A).F l z| ≤ b.B) : p.Stem J A r n z := by
  induction n with
  | zero =>
    obtain ⟨s,hs⟩ := h.begins
    exact ⟨f.body_balanced r.positive r.power h.matrix z,s,hs z hz (hv 0 le_rfl)⟩
  | succ n ih =>
    have h₀ := ih (Nat.le_of_succ_le hn) (fun l hl => hv l (Nat.le_succ_of_le hl))
    obtain ⟨ha,hs,_⟩ := h.land hn h₀
    obtain ⟨hrec,hrad⟩ := h.retained hn h₀
    have hu := hv (n+1) le_rfl
    have hi := MeanPath.retained hrec b.pos.1 (by linarith only [h.wide,b.pos.1]) hrad hu
    refine ⟨ha,p.run.gauge n hn,(p.run.gauge n hn).depart hs ?_ hu⟩
    have ho : p.obs n z = (p.run.gauge n hn).sample (p.state (n+1) z) :=
      congrFun (p.at_step hn) z
    rw [← ho]
    exact hi

end Walk
end Critical.Shield.Method.Vary.MatrixStart
