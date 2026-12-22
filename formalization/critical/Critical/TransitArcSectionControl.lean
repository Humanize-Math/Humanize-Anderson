import Critical.TransitArcMeasuredEntry
import Critical.TransitArcSensor

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance arcSectionFinishInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {γ : ℝ} {q : Plan γ} {e : Method q.setup}


variable {F : ℝ → State → Fast} {M N H V E ρ : ℝ}


def SectionControl (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method s.setup)
    (B J V : ℝ) (r : Rules) (κ : ℝ) : Prop :=
  ∃ K δ, 1 ≤ K ∧ 0 < δ ∧ IntervalTests W φ m B J V r K δ κ

variable {p f A z}

theorem SectionControl.compare (h : SectionControl W φ m B J b.B r κ)
    (hc : p.Courses f A J H u) (hw : p.FullTop f A z J u) (hk : 0 < κ) :
    p.InitialSweep f A z J u κ ∧ ∃ K δ, 1 ≤ K ∧ 0 < δ ∧
      p.PairedStrips f A z J u K δ κ ∧ p.PairedStrips f A z J u K δ (24*κ) := by
  obtain ⟨K,δ,hK,hδ,ht⟩ := h
  exact ht.compare hc hw hK hδ hk

def CoordinateControl (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method s.setup)
    (B J V : ℝ) (r : Rules) (κ : ℝ) : Prop :=
  SensorBounds W φ m B J V r κ ∨ SectionControl W φ m B J V r κ

theorem CoordinateControl.compare (h : CoordinateControl W φ m B J b.B r κ)
    (hc : p.Courses f A J H u) (hw : p.FullTop f A z J u) (hk : 0 < κ) :
    p.InitialSweep f A z J u κ ∧ ∃ K δ, 1 ≤ K ∧ 0 < δ ∧
      p.PairedStrips f A z J u K δ κ ∧ p.PairedStrips f A z J u K δ (24*κ) := by
  rcases h with h|h
  · exact ((h.readings hk).tests hk hc hw).compare hk
  exact h.compare hc hw hk

end Batch
end Critical.Shield.Method.Vary
