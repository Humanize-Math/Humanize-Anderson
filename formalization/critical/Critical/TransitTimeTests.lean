import Critical.TransitEntranceOpen

/-! No path comparison is required among the chart tests.
The first comparison of fields places each shot in the surviving interval. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitEntranceTestInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 350000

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

open MeanPath

variable (rates : Contact.Rates)

def TimeTests (u J : ℝ) : Prop :=
  let v := p.installed f A z J
  let align := v.align φ W d B s m
  let R := (3/2)*b.B
  let T := 4*(2*b.B)
  z.η < 1/512 ∧
  (∃ σ : ℝ, 0 < σ ∧ ∀ U : ℝ, 0 < U →
    p.GateTests f A u U J ∧
    p.BandEdges f A z u J R U ∧
    (p.Changes f A z u J U → v.JointAlternative φ W d B s m (v.radialChoice d B s)
      (Half.Domain W φ m 2 B J T) align J T u U σ)) ∧
  ∃ C : ℝ, 7 ≤ C ∧ p.ReturnPass f A z rates u J C


variable {p f A z rates} {u : ℝ} {e : TailRange} [StandardBorelSpace Ω] [Nonempty Ω]


theorem TimeTests.read (h : p.TimeTests f A z rates u J)
    (hh : p.Reached u J A f)
    (hβ : 2*d.s.β ≤ 1) (ht : 30/d.s.β ≤ scale k) (hmass : b.M < J)
    (hr : Control W φ m 2 B J b.B A k) (ha : 4*(2*b.B) ≤ A)
    (hw : ∀ᶠ N in atTop, ∀ s : Gauge W φ m B N, s.Works J b.B)
    (hp : p.OuterReads f A u J)
    (history : ∀ᶠ i in Cutoff.approach u, Nonempty ((p.plan f A i).History b (Seed.copy W 0) i))
    (hb : 0 < B) (hf : MeasuredFamily W φ m u B J A b f)
    (hs : Chart.SeedRange φ (Seed.copy W 0) d.s.β 2 B)
    (data : Tilt.Data W φ m 2 B J (4*(2*b.B)) rates e (|m.badRate|+12))
    (norms : Collar.normalized m) :
    p.ReadTests f A z rates u J := by
  obtain ⟨hη,⟨σ,hσ,hstep⟩,hret⟩ := h
  refine ⟨hη,?_,⟨σ,hσ,hstep⟩,hret⟩
  intro U hU
  have hfirst := (hstep U hU).1.comparison z hU hb norms hs data hmass.le history
  exact p.top_read f A z hf hp hmass hβ ht hr data (by linarith only [b.pos.1]) ha
    (by linarith only [b.pos.1,ha]) hw hh history hfirst


end Batch
end Critical.Shield.Method.Vary
