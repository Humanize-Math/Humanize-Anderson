import Critical.TransitArcChoice
import Critical.TransitArcJoint
import Critical.TransitMidNatural
import Critical.TransitJointMatched
import Critical.TransitJointDual
import Critical.TransitLevelSpeed
import Critical.TransitGateWhile
import Critical.TransitGateReturned

/-! A common two-scale comparison for the bounded continuation and
the return argument. Both use the actual pair of shot endpoints. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitPairSegmentsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


variable {rates : Contact.Rates}

def PairSegments (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method s.setup)
    (B J V : ℝ) (r : Rules) (z : Transit) : Prop :=
  z.η < 1/512 ∧ 8*(2*z.σ) < min (r.c/2) (d.s.β/120) ∧ StripTests W φ m B J V r

variable {p f A z} {u : ℝ} {e : TailRange} [StandardBorelSpace Ω] [Nonempty Ω]


theorem PairSegments.guided (h : PairSegments W φ m B J b.B r z) (hr : r.δ < 1/4) (hb : 2*d.s.β ≤ 1)
    (hu : d.s.β ≤ 1/100000000) (hJ₀ : 1 ≤ J) (hJ : Half.threshold φ 2 B ((3/2)*b.B) < J-1) (hd : d.s.β ≤ 10*s.δ)
    (hB : 0 < B) (norms : Collar.normalized m)
    (hclip₁ : Alarm.OffBall.Clipping W φ (Gauge.crudePrice m.half + 2) (B/2))
    (hcore₁ : ∀ᶠ H in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop, Gauge.Core W φ m.half B J H N)
    (hsup : ∀ᶠ N in atTop, ∀ v : Gauge W φ m.half B N, v.Supplied)
    (hlevel : Gauge.LevelWindows W φ m B b.B)
    (hprof : m.Profiles) (hbox : Outer.threshold φ + 1 ≤ b.M)
    (hsize : ScanSize φ d.s.β rates b.B)
    (hs : Chart.SeedRange φ (Seed.copy W 0) d.s.β 2 B)
    (hj : b.M < J) (hm : massPrice φ B b.B < J)
    (hgain : ∀ᶠ N in atTop, Gain W φ m B J b.B A N r)
    (hworks : ∀ᶠ N in atTop, ∀ w : Gauge W φ m B N, w.Works J b.B)
    (hwindows : ∀ᶠ N in atTop, GateWindow W φ m B J b.B N)
    (hwindows₂ : ∀ᶠ N in atTop, GateWindow W φ m B J (2*b.B) N)
    (hrays : ∀ᶠ N in atTop, GateRays W φ m B J b.B N r)
    (hhalf : ∀ᶠ N in atTop, GateWindow W φ m.half B J b.B N)
    (hsight : ∀ᶠ N in atTop, GateSight W φ m B J b.B N r ∧ GateSight W φ m.half B J b.B N r)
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
  obtain ⟨hη,hσ₀,κ,hκ,hκ',hreadout,hnatural⟩ := h
  obtain ⟨hinit,K,δ,hK,hδ,hmodes,hrest⟩ :=
    hreadout.compare (p.courses f A hd hs hj hf tests hstage) hwide hκ
  have hsigned := (hnatural.motions hu hκ' hκ).signed hu hclip₁ hcore₁
  have hrate := hsigned.tests hu hsup hclip₁ hcore₁
  have h₀ := p.gate_tests f A z zero_lt_one hr hb hd hB norms hs hj hm hgain hworks hwindows
    hrays data hA ctrl hf tests history
  obtain ⟨_,hw₀⟩ := hwindows.exists
  have hlast := p.face_last f A z hB norms hη hd hs hj hbox hsize
    (by linarith only [hw₀.radius]) hwindows₂ data history h₀
  have hT : 5*b.B < 4*(2*b.B) := by linarith only [b.pos.1]
  have ha : 6*b.B ≤ A := by linarith only [b.pos.1,hA]
  have hfirst₀ := h₀.comparison z zero_lt_one hB norms hs data hj.le history
  have htread := p.top_read f A z hf hp hj hb ht ctrl data hT hA ha hworks hh history hfirst₀
  have hg := p.central_guard f A z hr hd hs hj hwide ha ctrl hf tests hh history hstage hreads htread
  obtain ⟨hl,hh'⟩ := lt_min_iff.mp hσ₀
  have hρ : 0 < 8*(2*z.σ) := by linarith only [z.decay]
  have hl' : 8*(2*z.σ) < min r.c (d.s.β/120) := lt_min (by linarith only [hl,hρ]) hh'
  have hs₀ := hsight.mono fun _ h => h.1
  have hc₀ := p.central_read f A z hd hρ hl hh' hg hstd hs hj hwindows hs₀ data ha
    ctrl hf tests hh history hstage
  have hlow := p.low_read f A z hd hρ hl hh' hstd hs hj hwindows hs₀ data hwide ha ctrl hf tests hstage
  have hcut := p.cut_prices f A z hd hρ hl hh' hbox hsize hs hj hwindows hs₀ data hwide ha
    ctrl hf tests hh history hstage
  have hsuf := p.suffix f A z hd hb hρ hl hh' hbox hsize hs hj hwindows hhalf hsight data
    hwide hf tests hstd hstage
  have hread := p.interior_read f A z hd hl' hsize hs hj hwindows data ha hf tests hstd hstage
  have hstart := p.interior_start f A z hd hl' hsize hs hj hwindows data ha hf tests hstd hstage
  have hscan := p.scan_marks f A z hr hb hd hprof hbox hsize hs hj hm hgain hworks hwindows
    hrays ha ctrl hf tests
  have hseg := (p.installed f A z J).end_segments φ W d B s m hB norms hs data z.pos hη
  obtain ⟨C',hC',htravel⟩ := p.travelled f A z hr hd hs hj ha ctrl hf tests hh history
    hstage hreads htread hp
  have hbase := p.base_registered f A z hd hs hj hwide ha ctrl hf tests hh history hstage
  have hclose := hmodes.fast hK hδ hκ hbase hinit htravel hC' hg hwide
  have hrapid := p.dual_reach f A z hrate hlevel hh' hs hJ₀ hJ hw₀.radius hwindows₂ data hseg
  have hcost := hclose.level hrate.rate hs hJ₀ hJ data hh'
  have hlift := hcost.lifts htravel hC' hlevel hs hJ₀ hJ hwindows₂ data
  have hadj := hlift.adjustments hs hJ₀ hJ hw₀.radius hwindows₂ data hseg
  have hm' := (hadj.chords hσ₀ hc₀ hsuf hstart).marks hcut hsuf hread hscan hlast
    hB norms hη hs data hf hwide hh ha ctrl history
  refine ⟨hη,⟨z.σ,z.decay,?_⟩,hm'.passes hr hj ha ctrl hf hh hwide hreads hp hkeep hc hreal⟩
  intro U hU
  have hgate := p.gate_tests f A z hU hr hb hd hB norms hs hj hm hgain hworks hwindows hrays
    data hA ctrl hf tests history
  have hfirst := hgate.comparison z hU hB norms hs data hj.le history
  have hpair := p.top_read f A z hf hp hj hb ht ctrl data hT hA ha hworks hh history hfirst
  have hadv := p.advance_guard f A z hstd hB hU hf hmount hreads hpair hr hj
    hb ht ctrl data hT hA ha hworks hh history hfirst htop
  have hac := p.accept f A z hstd hB hU hf hmount hj hb ht ctrl data hT hA ha hworks hh history
    hfirst hadv.visible
  have hgap := p.open_gap f A z hB hU hJ₀ hJ hf hmount history hs data hseg h₀ hcut hadv.visible
  have hcont := hadj.while_low hu hc₀ hlow hseg hgap hcut htop hadv.visible hac
  have hside := hcont.sides hstd ha ctrl hstage hf history hU
  refine ⟨hside.edges hkeep hac hc hreal,fun hchange => .inr ?_⟩
  intro hi
  have hjoint := hcont.record hstd ha ctrl hstage hf history hU hadv.visible hac hlow hchange
  have hband := p.band_registered f A z hU history hadv.visible hac hchange
  exact hrest.joint hK hδ hκ hU hi hband hjoint hrapid
    (p.installed_exact f A z hB hU hmount hi) hseg

end Batch
end Critical.Shield.Method.Vary
