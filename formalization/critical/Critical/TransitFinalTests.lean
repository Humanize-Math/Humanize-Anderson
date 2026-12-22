import Critical.TransitDirectStep
import Critical.TransitPassage

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitFinalTestsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

/-- The single-path input is a bound for the actual reads and their
mass derivatives. There is no separate moment test on unsmoothed probes. -/
def FinalTests (u J : ℝ) : Prop :=
  let v := p.installed f A z J
  let align := v.align φ W d B s m
  let R := (3/2)*b.B
  let T := 4*(2*b.B)
  z.η < 1/512 ∧
  (∀ᶠ i in Cutoff.approach u, v.FirstStart φ W d B s m R i) ∧
  v.ProfilePath u ∧
  (∃ σ : ℝ, 0 < σ ∧ ∀ U : ℝ, 0 < U →
    p.SideSteps f A z u J R U ∧
    v.DirectSteps φ W d B s m u U ∧
    v.OffModes φ W d B s m (v.radialChoice d B s)
      (Half.Domain W φ m 2 B J T) align u U σ) ∧
  ∃ C : ℝ, 7 ≤ C ∧ p.ReturnTests f A z rates u J C

end Batch
end Critical.Shield.Method.Vary

