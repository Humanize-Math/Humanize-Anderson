import Critical.TransitResolve
import Critical.TransitFinalTests

/-! Initial and displaced mass comparisons use a single scalar on
each mesh. The first non-dyadic comparison and endpoint estimates
are only requested where the corresponding states are safe. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitShiftTestsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def ShiftTests (u J : ℝ) : Prop :=
  let v := p.installed f A z J
  let align := v.align φ W d B s m
  let R := (3/2)*b.B
  let T := 4*(2*b.B)
  z.η < 1/512 ∧
  (∀ᶠ i in Cutoff.approach u, v.FirstStart φ W d B s m R i) ∧
  v.ProfilePath u ∧
  (∃ σ : ℝ, 0 < σ ∧ ∀ U : ℝ, 0 < U →
    p.FirstComparison f A u U J ∧
    p.Edges f A z u J R U ∧
    v.OffModes φ W d B s m (v.radialChoice d B s)
      (Half.Domain W φ m 2 B J T) align u U σ) ∧
  ∃ C : ℝ, 7 ≤ C ∧ p.ReturnTests f A z rates u J C

variable {p f A z rates} {u : ℝ} {e : TailRange} [StandardBorelSpace Ω] [Nonempty Ω]

theorem ShiftTests.final_tests (h : p.ShiftTests f A z rates u J)
    (hstd : p.Standard) (hh : p.Reached u J A f)
    (hβ : 2*d.s.β ≤ 1) (ht : 30/d.s.β ≤ scale k) (hmass : b.M < J)
    (hr : Control W φ m 2 B J b.B A k) (ha : 4*(2*b.B) ≤ A)
    (hw : ∀ᶠ N in atTop, ∀ s : Gauge W φ m B N, s.Works J b.B)
    (history : ∀ᶠ i in Cutoff.approach u, Nonempty ((p.plan f A i).History b (Seed.copy W 0) i))
    (htop : p.SoundTop f A z J u)
    (hb : 0 < B) (hf : MeasuredFamily W φ m u B J A b f)
    (hm : ∀ v, p.Mounted v u J A f)
    (hs : Chart.SeedRange φ (Seed.copy W 0) d.s.β 2 B)
    (data : Tilt.Data W φ m 2 B J (4*(2*b.B)) rates e (|m.badRate|+12))
    (hj : 1 ≤ J) (hJ : Half.threshold φ 2 B ((3/2)*b.B) < J-1)
    (norms : Collar.normalized m) :
    p.FinalTests f A z rates u J := by
  obtain ⟨hη,hstart,hp,⟨σ,hσ,hstep⟩,hret⟩ := h
  refine ⟨hη,hstart,hp,⟨σ,hσ,?_⟩,hret⟩
  intro U hU
  obtain ⟨hfirst,hs',ho⟩ := hstep U hU
  have hl := p.later f A z hstd hb hU hf hm hp.single hmass hβ ht hr data
    (by linarith only [b.pos.1]) ha (by linarith only [b.pos.1,ha]) hw hh history hfirst htop
  have hc := hs'.stable hl htop history hb hU hf hm hp.single hs data hj
    (by linarith only [b.pos.1]) hJ (by linarith only [b.pos.1])
    norms hη hstart
  exact ⟨hs'.steps hU hl htop (hc.changes hb hU hm hp.single),
    hc.direct hb hU hm hp.single hl,ho⟩

end Batch
end Critical.Shield.Method.Vary
