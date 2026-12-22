import Critical.TransitShiftTests
import Critical.TransitGateApply
import Critical.TransitBandEdges

/-! The non-dyadic entrance and the single stopped test at each
vertex imply all auxiliary mass separation conditions. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitBandTestsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def BandTests (u J : ℝ) : Prop :=
  let v := p.installed f A z J
  let align := v.align φ W d B s m
  let R := (3/2)*b.B
  let T := 4*(2*b.B)
  z.η < 1/512 ∧
  v.ProfilePath u ∧
  (∃ σ : ℝ, 0 < σ ∧ ∀ U : ℝ, 0 < U →
    p.GateTests f A u U J ∧
    p.BandEdges f A z u J R U ∧
    v.OffModes φ W d B s m (v.radialChoice d B s)
      (Half.Domain W φ m 2 B J T) align u U σ) ∧
  ∃ C : ℝ, 7 ≤ C ∧ p.ReturnTests f A z rates u J C

variable {p f A z rates} {u : ℝ} {e : TailRange} [StandardBorelSpace Ω] [Nonempty Ω]

theorem BandTests.shift {H : ℝ} (h : p.BandTests f A z rates u J)
    (history : ∀ᶠ i in Cutoff.approach u, Nonempty ((p.plan f A i).History b (Seed.copy W 0) i))
    (htop : p.SoundTop f A z J u)
    (hb : 0 < B) (hf : MeasuredFamily W φ m u B J A b f)
    (hm : ∀ v, p.Mounted v u J A f)
    (hs : Chart.SeedRange φ (Seed.copy W 0) d.s.β 2 B)
    (data : Tilt.Data W φ m 2 B J (4*(2*b.B)) rates e (|m.badRate|+12))
    (big : Tilt.Data W φ m 2 B J (4*(10*b.B)) rates e (|m.badRate|+12))
    (hj : 1 ≤ J) (hJ : Half.threshold φ 2 B ((3/2)*b.B) < J-1)
    (norms : Collar.normalized m) (hr : 1 ≤ b.B) (hM : b.M ≤ J)
    (hg : ∀ᶠ N in atTop, Nonempty (Gauge W φ m B N))
    (hw : ∀ᶠ N in atTop, ∀ w : Gauge W φ m B N, w.Works J (8*b.B))
    (hri : ∀ᶠ N in atTop, ∀ w : Gauge W φ m B N, w.Ridge J (8*b.B) H) :
    p.ShiftTests f A z rates u J := by
  let v := p.installed f A z J
  obtain ⟨hη,hp,⟨σ,hσ,hstep⟩,hret⟩ := h
  have hstart := (hstep 1 zero_lt_one).1.first_start z
  have hclose := v.close_on_band φ W d B s m big rfl hj hr hJ (by linarith only [hr])
    hs hb norms z.pos hη hg hw hri
  refine ⟨hη,hstart,hp,⟨σ,hσ,?_⟩,hret⟩
  intro U hU
  obtain ⟨hg',hedges,hmode⟩ := hstep U hU
  exact ⟨hg'.comparison z hU hb norms hs data hM history,
    hedges.edges htop history hb hU hf hm hp.single hs data hj b.pos.1 hJ
      (by linarith only [b.pos.1]) norms hη hstart hclose,hmode⟩


end Batch
end Critical.Shield.Method.Vary
