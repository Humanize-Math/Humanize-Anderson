import PaperAlignment.PowerMicroSamplePrice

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
theorem expanded_price {x : State} (h : s.Room (-A,x,0)) {R T : ℝ}
    (hx : Trajectory.Body.Safe β J A x) (hi : Inward (s.sample x) P R T)
    (ht : Through (s.sample x) P (-β*A) R) (hj : j < s.grid.k) (i : Fin (s.grid.tiles j).n) :
    (ν₀).real (broaden (s.potentialAt j (-A,x,0)) (h.alarmCell j i) (s.grid.t (j+1)) (gateWidth m)) ≤
      Real.exp (-(β/2)*A) := by
  have hL : h.data.i.length = A := by rw [data,record_length];simp
  refine (expanded_mask h hL hj i).trans ?_
  have hbase : s.fixedCourse h.pos x = s.sample x := by
    have hg (M : ℝ) (hp : 0 < M) (he : M = A) :
        s.fixedCourse hp x = s.sample x := by subst M; exact s.fixed_at_base x
    exact hg _ h.pos (neg_neg A)
  exact sample_price (s:=s) (x:=x) (a:=s.fixedCourse h.pos x) (P:=P) (A:=A) (j:=j)
    hbase hx hi ht hj i
end Critical.Shield.Method.Vary.Gauge.Room
end
