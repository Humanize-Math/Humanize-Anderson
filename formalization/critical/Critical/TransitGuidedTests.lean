import Critical.TransitGateClosed
import Critical.TransitTimeTests

/-! The first displacement comparison follows by continuation from the
first successful stop. Only the later boundaries remain in the data. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitGuidedTestInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def GuidedTests (u J : ℝ) : Prop :=
  let v := p.installed f A z J
  let align := v.align φ W d B s m
  let R := (3/2)*b.B
  let T := 4*(2*b.B)
  z.η < 1/512 ∧
  (∃ σ : ℝ, 0 < σ ∧ ∀ U : ℝ, 0 < U →
    p.BandEdges f A z u J R U ∧
    (p.Changes f A z u J U → v.JointAlternative φ W d B s m (v.radialChoice d B s)
      (Half.Domain W φ m 2 B J T) align J T u U σ)) ∧
  ∃ C : ℝ, 7 ≤ C ∧ p.ReturnPass f A z rates u J C


variable {p f A z rates} {u : ℝ} {e : TailRange} [StandardBorelSpace Ω] [Nonempty Ω]


theorem GuidedTests.time (h : p.GuidedTests f A z rates u J) (hr : r.δ < 1/4) (hb : 2*d.s.β ≤ 1) (hd : d.s.β ≤ 10*s.δ)
    (hB : 0 < B) (norms : Collar.normalized m)
    (hs : Chart.SeedRange φ (Seed.copy W 0) d.s.β 2 B)
    (hj : b.M < J) (hm : massPrice φ B b.B < J)
    (hgain : ∀ᶠ N in atTop, Gain W φ m B J b.B A N r)
    (hworks : ∀ᶠ N in atTop, ∀ w : Gauge W φ m B N, w.Works J b.B)
    (hwindows : ∀ᶠ N in atTop, GateWindow W φ m B J b.B N)
    (hrays : ∀ᶠ N in atTop, GateRays W φ m B J b.B N r)
    (data : Tilt.Data W φ m 2 B J (4*(2*b.B)) rates e (|m.badRate|+12))
    (hA : 4*(2*b.B) ≤ A)
    (ctrl : Control W φ m 2 B J b.B A k)
    (hf : MeasuredFamily W φ m u B J A b f)
    (tests : p.SignalTests u J A f)
    (history : ∀ᶠ i in Cutoff.approach u, Nonempty ((p.plan f A i).History b (Seed.copy W 0) i)) :
    p.TimeTests f A z rates u J := by
  obtain ⟨hη,⟨σ,hσ,hrest⟩,hret⟩ := h
  refine ⟨hη,⟨σ,hσ,?_⟩,hret⟩
  intro U hU
  exact ⟨p.gate_tests f A z hU hr hb hd hB norms hs hj hm hgain hworks hwindows hrays
    data hA ctrl hf tests history,hrest U hU⟩

end Batch
end Critical.Shield.Method.Vary
