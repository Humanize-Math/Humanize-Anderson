import Critical.TransitJointAlternative
import Critical.TransitRegisterStep
import Critical.TransitGuardSide
import Critical.TransitGuardContinue
import Critical.TransitBandTests

/-! Local comparison data for the physical chart. For bounded
shots the only adjacent clock comparison supplied independently is
the one across the non-dyadic entrance. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitReadTestInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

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

def ReadFinal (u J : ℝ) : Prop :=
  let v := p.installed f A z J
  let align := v.align φ W d B s m
  let R := (3/2)*b.B
  let T := 4*(2*b.B)
  z.η < 1/512 ∧
  (∀ᶠ i in Cutoff.approach u, v.FirstStart φ W d B s m R i) ∧
  v.SinglePath u ∧
  (∃ σ : ℝ, 0 < σ ∧ ∀ U : ℝ, 0 < U →
    p.SideSteps f A z u J R U ∧
    v.DirectSteps φ W d B s m u U ∧
    (p.registered f A z J).DirectSteps φ W d B s m u U ∧
    v.JointAlternative φ W d B s m (v.radialChoice d B s)
      (Half.Domain W φ m 2 B J T) align J T u U σ) ∧
  ∃ C : ℝ, 7 ≤ C ∧ p.ReturnPass f A z rates u J C


def ReadTests (u J : ℝ) : Prop :=
  let v := p.installed f A z J
  let align := v.align φ W d B s m
  let R := (3/2)*b.B
  let T := 4*(2*b.B)
  z.η < 1/512 ∧
  (∀ U, 0 < U → p.TopRead f A z u U J) ∧
  (∃ σ : ℝ, 0 < σ ∧ ∀ U : ℝ, 0 < U →
    p.GateTests f A u U J ∧
    p.BandEdges f A z u J R U ∧
    (p.Changes f A z u J U → v.JointAlternative φ W d B s m (v.radialChoice d B s)
      (Half.Domain W φ m 2 B J T) align J T u U σ)) ∧
  ∃ C : ℝ, 7 ≤ C ∧ p.ReturnPass f A z rates u J C


variable {p f A z rates} {u : ℝ} {e : TailRange} [StandardBorelSpace Ω] [Nonempty Ω]

theorem ReadTests.final {H : ℝ} (h : p.ReadTests f A z rates u J)
    (hstd : p.Standard) (hh : p.Reached u J A f)
    (hβ : 2*d.s.β ≤ 1) (ht : 30/d.s.β ≤ scale k) (hmass : b.M < J)
    (hr : Control W φ m 2 B J b.B A k) (ha : 4*(2*b.B) ≤ A)
    (hw : ∀ᶠ N in atTop, ∀ s : Gauge W φ m B N, s.Works J b.B)
    (hδ : r.δ < 1/4) (hreads : p.RetainedReads f A u)
    (history : ∀ᶠ i in Cutoff.approach u, Nonempty ((p.plan f A i).History b (Seed.copy W 0) i))
    (htop : p.SoundTop f A z J u)
    (hb : 0 < B) (hf : MeasuredFamily W φ m u B J A b f)
    (hm : ∀ v, p.Mounted v u J A f)
    (hs : Chart.SeedRange φ (Seed.copy W 0) d.s.β 2 B)
    (data : Tilt.Data W φ m 2 B J (4*(2*b.B)) rates e (|m.badRate|+12))
    (big : Tilt.Data W φ m 2 B J (4*(10*b.B)) rates e (|m.badRate|+12))
    (hj : 1 ≤ J) (hJ : Half.threshold φ 2 B ((3/2)*b.B) < J-1)
    (norms : Collar.normalized m) (hr₁ : 1 ≤ b.B)
    (hg : ∀ᶠ N in atTop, Nonempty (Gauge W φ m B N))
    (hw' : ∀ᶠ N in atTop, ∀ w : Gauge W φ m B N, w.Works J (8*b.B))
    (hri : ∀ᶠ N in atTop, ∀ w : Gauge W φ m B N, w.Ridge J (8*b.B) H) :
    p.ReadFinal f A z rates u J := by
  let v := p.installed f A z J
  obtain ⟨hη,hpair,⟨σ,hσ,hstep⟩,hret⟩ := h
  have hstart := (hstep 1 zero_lt_one).1.first_start z
  have hclose := v.close_on_band φ W d B s m big rfl hj hr₁ hJ (by linarith only [hr₁])
    hs hb norms z.pos hη hg hw' hri
  have hall (U) (hU : 0 < U) :
      p.Visible f A z u U J ∧ p.Stable f A z u J U ∧ p.Changes f A z u J U := by
    obtain ⟨hg',hedges,_⟩ := hstep U hU
    have hfirst := hg'.comparison z hU hb norms hs data hmass.le history
    have hadv := p.advance_guard f A z hstd hb hU hf hm hreads (hpair U hU) hδ hmass
      hβ ht hr data (by linarith only [b.pos.1]) ha (by linarith only [b.pos.1,ha])
      hw hh history hfirst htop
    have hstable := hedges.visible_stable htop history hb hU hf hm hadv.visible hs data hj
      b.pos.1 hJ (by linarith only [b.pos.1]) norms hη hstart hclose
    exact ⟨hadv.visible,hstable,hstable.guarded_changes hb hU hm hadv.visible⟩
  have hpath : v.SinglePath u := by
    intro U hU
    obtain ⟨hv,_,hc⟩ := hall U hU
    exact ⟨r.outerCost,r.δ,r.c,r.outer_one,r.power,hδ,r.rate,hv.complete hc hU history⟩
  refine ⟨hη,hstart,hpath,⟨σ,hσ,?_⟩,hret⟩
  intro U hU
  obtain ⟨hg',hedges,hmode⟩ := hstep U hU
  obtain ⟨hv,hstable,hc⟩ := hall U hU
  have he := hedges.edges htop history hb hU hf hm hpath hs data hj b.pos.1 hJ
    (by linarith only [b.pos.1]) norms hη hstart hclose
  have hfirst := hg'.comparison z hU hb norms hs data hmass.le history
  have hac := p.accept f A z hstd hb hU hf hm hmass hβ ht hr data
    (by linarith only [b.pos.1]) ha (by linarith only [b.pos.1,ha])
    hw hh history hfirst hv
  have hdir := hstable.direct hb hU hm hpath hv.later
  exact ⟨he.steps hU hv.later htop hc,hdir,hac.register hc hU hdir,hmode hc⟩


end Batch
end Critical.Shield.Method.Vary
