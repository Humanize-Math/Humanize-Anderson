import Critical.StripGauge
import Critical.StripConstruct
import Critical.RadialRoute

/-! Initial mass is the only shooting parameter. It is carried by a
composition of the endpoint maps, using the same ODE at every trial
mass. The extra gauge is used only to totalize the sequence of readings. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open Trajectory (StripChain)
open Shooting MeanPath
variable {i : Cutoff} {k n : ℕ}

structure Descent (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (i : Cutoff) (k : ℕ) where
  extra : Gauge W φ m B (scale k)
  gauge : ∀ n, n < i.last+1-k → Gauge W φ m B (i.stopLength (n+1))
  chain : ∀ n, n < i.last+1-k → StripChain State (-i.stopLength n) (-i.stopLength (n+1))

namespace Descent
variable (p : Descent W φ m B i k)

def send (n : ℕ) (x : State) : State :=
  if h : n < i.last+1-k then (p.chain n h).node x (p.chain n h).n else x

def body : ℕ → ℝ → State
  | 0 => Trajectory.Body.entry i
  | n+1 => p.send n ∘ body n

theorem next (h : n < i.last+1-k) (z : ℝ) :
    p.body (n+1) z = (p.chain n h).node (p.body n z) (p.chain n h).n := by
  rw [body,Function.comp_apply,send,dif_pos h]

theorem continuous (n : ℕ) : Continuous (p.body n) := by
  induction n with
  | zero => rw [body]; exact entry_cont _
  | succ n ih =>
    rw [body]
    have hc : Continuous (p.send n) := by
      unfold send
      by_cases h : n < i.last+1-k
      · simp only [dif_pos h]
        exact (p.chain n h).node_cont _
      · simp only [dif_neg h]
        exact continuous_id
    exact hc.comp ih

def observations (n : ℕ) : ℝ → Course (Space Ω) m :=
  if h : n < i.last+1-k then (p.gauge n h).sample ∘ p.body (n+1)
  else p.extra.sample ∘ p.body (n+1)

theorem at_step (h : n < i.last+1-k) :
    p.observations n = (p.gauge n h).sample ∘ p.body (n+1) := by
  rw [observations,dif_pos h]

theorem times (h : n < i.last+1-k) (z : ℝ) :
    (p.observations n z).i.length = i.stopLength (n+1) := by
  rw [p.at_step h]
  exact (p.gauge n h).at_length _

end Descent
end Critical.Shield.Method.Vary
