import Critical.TransitArcZeroInput
import Critical.TransitArcSensor

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance joinedSensorFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
local notation "State" => Trajectory.Body

open Trajectory (Rules Chart)

namespace Batch
variable {α B J : ℝ} {d : LocalPlan (α/2)} {s : Seed.Plan d.s.β} {m : Method s.setup}
  {r : Rules} {k : ℕ} {b : MassBox φ}
  (p : Batch W φ m B r k) (f : ∀ i, Option (Launch W i b)) (A : ℝ)
  (z : Transit) {i : Cutoff} {j : ℕ} {x : ℝ}

open Trajectory.Chart MeanPath
variable {u : ℝ}
open Trajectory.Body.Link


open LinearFlow Gauge

variable {R T K δ κ L ξ D U : ℝ}

open Trajectory (StripChain)
variable {γ : ℝ} {q : Plan γ} {e : Method q.setup}
  {F : ℝ → State → Fast} {M N H V : ℝ}

variable {A A' : ℝ} {g : Gauge W φ e B (scale j)}
    {g' : Gauge W φ e.half B (scale (j+1))}

def joined (g : Gauge W φ e B (scale j)) (g' : Gauge W φ e.half B (scale (j+1)))
    (R T A A' : ℝ) (F : ℝ → State → Fast) (M : ℝ) (x : State) :=
  if M = scale j then g.sensor R T A (scale j) x
  else if M = scale (j+1) then g'.sensor R T A' (scale j) x
  else F M (0,x.2)

theorem joined_entry (i : Cutoff) (c : ℝ) :
    joined g g' R T A A' F i.length (Trajectory.Body.entry i c) =
      joined g g' R T A A' F i.length (Trajectory.Body.entry i 0) := rfl

theorem joined_match {J' : ℝ} (hg : g.Transverse J' R A D T)
    (hg' : g'.Transverse J' R A' D T)
    (ha : 5*R ≤ A) (ha' : 5*R ≤ A') (hγ : d.s.β ≤ γ)
    (hn : OffNodes γ q.setup.g B) {E : ℝ} (hE : 0 ≤ E) :
    let Y := joined g g' R T A A' F
    Reproduces W φ m e B J V R T D (scale j) E j Y ∧
    Reproduces W φ m e.half B J V R T D (scale j) E (j+1) Y := by
  intro Y
  constructor
  · intro v w hw _ a hz
    have hu := extend_ends hw (show d.s.β/2 ≤ γ by linarith only [hγ,q.beta])
    have he := hg.sensor ha (hn.1 j) hu v _ hz
    simpa only [Y,joined,if_true,he,dist_self] using hE
  intro v w hw _ a hz
  have hu := extend_ends hw (show d.s.β/2 ≤ γ/2 by linarith only [hγ])
  have he := hg'.sensor ha' (hn.2 (j+1)) hu v _ hz
  have hh : scale (j+1) ≠ scale j := by rw [scale_succ]; linarith only [scale_pos j]
  simpa only [Y,joined,if_neg hh,if_true,he,dist_self] using hE

end Batch
end Critical.Shield.Method.Vary
