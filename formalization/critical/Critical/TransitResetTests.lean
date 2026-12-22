import Critical.TransitScanChords
import Critical.TransitReturnChord
import Critical.TransitReturnPass
import Critical.TransitGuidedTests
import Critical.TransitResetEdges

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitResetTestsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 840000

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

def SegmentTests (u J : ℝ) : Prop :=
  let v := p.installed f A z J
  let align := v.align φ W d B s m
  let R := (3/2)*b.B
  let T := 4*(2*b.B)
  z.η < 1/512 ∧
  (∃ σ : ℝ, 0 < σ ∧ ∀ U : ℝ, 0 < U →
    p.BandSides f A z u J R U ∧
    v.OffModes φ W d B s m (v.radialChoice d B s)
      (Half.Domain W φ m 2 B J T) align u U σ) ∧
  p.SegmentChords f A z rates u J


variable {p f A z rates} {u : ℝ} {e : TailRange} [StandardBorelSpace Ω] [Nonempty Ω]


theorem SegmentTests.guided (h : p.SegmentTests f A z rates u J) (hr : r.δ < 1/4) (hb : 2*d.s.β ≤ 1) (hd : d.s.β ≤ 10*s.δ)
    (hB : 0 < B) (norms : Collar.normalized m)
    (hprof : m.Profiles) (hbox : Outer.threshold φ + 1 ≤ b.M)
    (hsize : ScanSize φ d.s.β rates b.B)
    (hs : Chart.SeedRange φ (Seed.copy W 0) d.s.β 2 B)
    (hj : b.M < J) (hm : massPrice φ B b.B < J)
    (hgain : ∀ᶠ N in atTop, Gain W φ m B J b.B A N r)
    (hworks : ∀ᶠ N in atTop, ∀ w : Gauge W φ m B N, w.Works J b.B)
    (hwindows : ∀ᶠ N in atTop, GateWindow W φ m B J b.B N)
    (hwindows₂ : ∀ᶠ N in atTop, GateWindow W φ m B J (2*b.B) N)
    (hrays : ∀ᶠ N in atTop, GateRays W φ m B J b.B N r)
    (hstage : ∀ N ≥ scale k, GateStage W φ m B J b.B A (4+2*|u|) N r)
    (data : Tilt.Data W φ m 2 B J (4*(2*b.B)) rates e (|m.badRate|+12))
    (hA : 4*(2*b.B) ≤ A)
    (ctrl : Control W φ m 2 B J b.B A k)
    (hf : MeasuredFamily W φ m u B J A b f)
    (tests : p.SignalTests u J A f)
    (history : ∀ᶠ i in Cutoff.approach u, Nonempty ((p.plan f A i).History b (Seed.copy W 0) i))
    (hstd : p.Standard) (hh : p.Reached u J A f)
    (ht : 30/d.s.β ≤ scale k) (hmount : ∀ v, p.Mounted v u J A f)
    (htop : p.SoundTop f A z J u) (hwide : p.FullTop f A z J u)
    (hreads : p.RetainedReads f A u) (hp : p.OuterReads f A u J)
    (hkeep : p.RetainedSites f A u J)
    {C : ℝ} (hc : 0 ≤ C)
    (hreal : ∀ᶠ Z : ℝ in atTop, ∀ N ∈ Icc Z (2*Z),
      LawRays W φ m B J b.B N Z C α r) :
    p.GuidedTests f A z rates u J := by
  obtain ⟨hη,⟨σ,hσ,hrest⟩,hret⟩ := h
  have h₀ := p.gate_tests f A z zero_lt_one hr hb hd hB norms hs hj hm hgain hworks hwindows
    hrays data hA ctrl hf tests history
  obtain ⟨_,hw₀⟩ := hwindows.exists
  have hlast := p.face_last f A z hB norms hη hd hs hj hbox hsize
    (by linarith only [hw₀.radius]) hwindows₂ data history h₀
  have hread := p.interior_read f A z hd hret.1 hsize hs hj hwindows data
    (by linarith only [b.pos.1,hA]) hf tests hstd hstage
  have hch := hret.chords hr hb hd hprof hbox hsize hs hj hm hgain hworks hwindows hrays
    (by linarith only [b.pos.1,hA]) ctrl hf tests hlast hread
  have hm' := hch.marks hB norms hη hs data hf hwide hh (by linarith only [b.pos.1,hA]) ctrl history
  refine ⟨hη,⟨σ,hσ,?_⟩,hm'.passes hr hj (by linarith only [b.pos.1,hA]) ctrl hf hh hwide
    hreads hp hkeep hc hreal⟩
  intro U hU
  obtain ⟨hside,_⟩ := hrest U hU
  have hgate := p.gate_tests f A z hU hr hb hd hB norms hs hj hm hgain hworks hwindows hrays
    data hA ctrl hf tests history
  have hfirst := hgate.comparison z hU hB norms hs data hj.le history
  have hT : 5*b.B < 4*(2*b.B) := by linarith only [b.pos.1]
  have ha : 6*b.B ≤ A := by linarith only [b.pos.1,hA]
  have hpair := p.top_read f A z hf hp hj hb ht ctrl data hT hA ha hworks hh history hfirst
  have hadv := p.advance_guard f A z hstd hB hU hf hmount hreads hpair hr hj
    hb ht ctrl data hT hA ha hworks hh history hfirst htop
  have hac := p.accept f A z hstd hB hU hf hmount hj hb ht ctrl data hT hA ha hworks hh history
    hfirst hadv.visible
  exact ⟨hside.edges hkeep hac hc hreal,fun _ => .inl (fun V hV => (hrest V hV).2)⟩

end Batch
end Critical.Shield.Method.Vary
