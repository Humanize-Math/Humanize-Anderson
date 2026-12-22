import PaperAlignment.PowerMicroFixedPrice
import PaperAlignment.PowerMicroRegular

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 130000
set_option pp.deepTerms false
set_option Elab.async false
set_option synthInstance.maxHeartbeats 120000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator
open MeanPath
variable {L R A M t ρ : ℝ} {w : Input} {s : Gauge W φ m B A} {j k : ℕ}
open Shot Alarm.OffBall Board.Micro

open scoped ContinuousMap
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

variable [StandardBorelSpace Ω] [Nonempty Ω]
theorem sample_price {x : State} {R T : ℝ} {a : Course (Space Ω) m}
    (hbase : a = s.sample x)
    (hx : Trajectory.Body.Safe β J A x) (hi : Inward (s.sample x) P R T)
    (ht : Through (s.sample x) P (-β*A) R) (hj : j < a.r.k) (i : Fin (a.r.tiles j).n) :
    (supply P).real (a.site j i).relaxed ≤ Real.exp (-(β/2)*A) := by
  have hr := base_regular (x:=x) hx s
  have hh := s.at_length x
  have hpre : priorSafe (s.sample x) P (s.sample x).r.k := by
    let a := s.sample x
    have he : a.r.logPoint a.r.k = -β*A := final_radius a
    have hf : Face a (-β*A) a.r.k := by
      refine ⟨le_rfl,?_⟩
      rw [← he]
      exact ⟨le_rfl,a.r.logPoint_mono (Nat.le_succ _)⟩
    exact hi.reliable.2 _ hf.bound (ht.near (by linarith only [hi.large]) hi.gap hf).1
  exact price_from_same (a:=a) (b:=s.sample x) (P:=P) (A:=A) (j:=j) hbase hr hpre hh hj i
end Critical.Shield.Method.Vary.Gauge.Room
end
