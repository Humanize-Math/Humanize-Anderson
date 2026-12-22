import Critical.TransitPassage
import Critical.TransitWideSelect

/-! Initial and displaced mass comparisons use a single scalar on
each mesh. The slope error is obtained from the fourth moments and
the survey estimates for this same family of methods. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitProbeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def ProbeTests (u J : ℝ) : Prop :=
  let v := p.installed f A z J
  let align := v.align φ W d B s m
  let R := (3/2)*b.B
  let T := 4*(2*b.B)
  z.η < 1/512 ∧
  (∃ L, Half.OnCourses W φ m 2 B J T (fun c => c.LocalFourth P L) ∧
    Half.OnCourses W φ m 2 B J T (fun c => c.PlainFourth P L)) ∧
  (∀ᶠ i in Cutoff.approach u, v.FirstStart φ W d B s m R i) ∧
  v.ProfilePath u ∧
  (∃ σ : ℝ, 0 < σ ∧ ∀ U : ℝ, 0 < U →
    p.SideSteps f A z u J R U ∧
    v.OffModes φ W d B s m (v.radialChoice d B s)
      (Half.Domain W φ m 2 B J T) align u U σ) ∧
  ∃ C : ℝ, 7 ≤ C ∧ p.ReturnTests f A z rates u J C

variable {p f A z rates} {u : ℝ} {e : TailRange} [StandardBorelSpace Ω] [Nonempty Ω]

theorem ProbeTests.transit (h : p.ProbeTests f A z rates u J)
    (hb : 0 < B) (hf : MeasuredFamily W φ m u B J A b f)
    (hm : ∀ v, p.Mounted v u J A f)
    (hs : Chart.SeedRange φ (Seed.copy W 0) d.s.β 2 B)
    (data : Tilt.Data W φ m 2 B J (4*(2*b.B)) rates e (|m.badRate|+12))
    (hj : 1 ≤ J) (hJ : Half.threshold φ 2 B ((3/2)*b.B) < J-1)
    (norms : Collar.normalized m)
    (screens : Alarm.Selection.Unbalanced.Screens W φ m 2 B (|m.badRate|+13)) :
    p.TransitTests f A z rates u J := by
  obtain ⟨hη,⟨L,hL,hL'⟩,hstart,hp,⟨σ,hσ,hstep⟩,hh⟩ := h
  have hn := Half.range data.peel data.seeds data.close data.high
  have o := Half.Readings.of_fourth data.bounds hn hb hη hL hL'
  refine ⟨hp,⟨σ,hσ,?_⟩,hh⟩
  intro U hU
  obtain ⟨hs',ho⟩ := hstep U hU
  exact ⟨hs'.lines hb hU hf hm hp.single hs data hj (by linarith only [b.pos.1]) hJ
    (by linarith only [b.pos.1]) norms (by linarith only [hη]) screens o hstart,ho⟩

end Batch
end Critical.Shield.Method.Vary
