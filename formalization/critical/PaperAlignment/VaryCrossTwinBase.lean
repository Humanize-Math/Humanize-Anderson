import PaperAlignment.VaryCrossBase
import PaperAlignment.VaryCrossTwinSection
import Critical.TransitPairSegments

/-! Standard path estimates kept before the two chosen inputs are
specialized to canonical terminal masses. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance varyCrossTwinBaseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1350000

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

/-- The standard array comes with its actual band registrations, the two
physical readings on either side of one dyadic step, and the analogue of
the same tests for a comparison against any matched pair of endpoints. -/
def TwinBase (J u : ℝ) : Prop :=
  let v := p.installed f A z J
  let V := Seed.copy W 0
  v.SinglePath u ∧
  (Trajectory.scheme (v.model φ V) φ V u).Approximation ∧
  (∀ U : ℝ, 0 < U → p.BandRegistered f A z J u U ∧ p.JointRecord f A z J u U ∧
    v.Accurate φ W d B s m u U) ∧
  (∀ᶠ j in atTop, v.EndSegments φ W d B s m J (4*(2*b.B)) j) ∧
  p.Courses f A J (4+2*|u|) u ∧ p.FullTop f A z J u ∧
  ∃ κ > (0:ℝ), TwinSection W φ m B J b.B r κ ∧ p.DualReach f A z J κ

variable {p f A z} {u : ℝ} {e : TailRange} [StandardBorelSpace Ω] [Nonempty Ω]


theorem twin_base (h : z.η < 1/512 ∧ 8*(2*z.σ) < min (r.c/2) (d.s.β/120) ∧
      TwinTests W φ m B J b.B r) (hr : r.δ < 1/4) (hb : 2*d.s.β ≤ 1)
    (hu : d.s.β ≤ 1/100000000) (hJ₀ : 1 ≤ J) (hJ : Half.threshold φ 2 B ((3/2)*b.B) < J-1) (hd : d.s.β ≤ 10*s.δ)
    (hB : 0 < B) (norms : Collar.normalized m)
    (hclip₁ : Alarm.OffBall.Clipping W φ (Gauge.crudePrice m.half + 2) (B/2))
    (hcore₁ : ∀ᶠ H in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop, Gauge.Core W φ m.half B J H N)
    (hsup : ∀ᶠ N in atTop, ∀ v : Gauge W φ m.half B N, v.Supplied)
    (hlevel : Gauge.LevelWindows W φ m B b.B)
    (hbox : Outer.threshold φ + 1 ≤ b.M)
    (hsize : ScanSize φ d.s.β rates b.B)
    (hs : Chart.SeedRange φ (Seed.copy W 0) d.s.β 2 B)
    (hj : b.M < J) (hm : massPrice φ B b.B < J)
    (hgain : ∀ᶠ N in atTop, Gain W φ m B J b.B A N r)
    (hworks : ∀ᶠ N in atTop, ∀ w : Gauge W φ m B N, w.Works J b.B)
    (hwindows : ∀ᶠ N in atTop, GateWindow W φ m B J b.B N)
    (hwindows₂ : ∀ᶠ N in atTop, GateWindow W φ m B J (2*b.B) N)
    (hrays : ∀ᶠ N in atTop, GateRays W φ m B J b.B N r)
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
    (big : Tilt.Data W φ m 2 B J (4*(10*b.B)) rates e (|m.badRate|+12))
    (hgauge : ∀ᶠ N in atTop, Nonempty (Gauge W φ m B N))
    (hworks' : ∀ᶠ N in atTop, ∀ w : Gauge W φ m B N, w.Works J (8*b.B))
    {H : ℝ}
    (hri : ∀ᶠ N in atTop, ∀ w : Gauge W φ m B N, w.Ridge J (8*b.B) H)
    (hα : 0 < α) (hα' : 20*α ≤ 1)
    {C : ℝ} (hc : 0 ≤ C)
    (hreal : ∀ᶠ Z : ℝ in atTop, ∀ N ∈ Icc Z (2*Z),
      LawRays W φ m B J b.B N Z C α r) :
    p.TwinBase f A z J u := by
  obtain ⟨hη,hσ₀,κ,hκ,hκ',hreadout,hnatural⟩ := h
  obtain ⟨hinit,K,δ,hK,hδ,hmodes,_⟩ :=
    hreadout.original.compare (p.courses f A hd hs hj hf tests hstage) hwide hκ
  have hsigned := (hnatural.motions hu hκ' hκ).signed hu hclip₁ hcore₁
  have hrate := hsigned.tests hu hsup hclip₁ hcore₁
  have h₀ := p.gate_tests f A z zero_lt_one hr hb hd hB norms hs hj hm hgain hworks hwindows
    hrays data hA ctrl hf tests history
  obtain ⟨_,hw₀⟩ := hwindows.exists
  have hT : 5*b.B < 4*(2*b.B) := by linarith only [b.pos.1]
  have ha : 6*b.B ≤ A := by linarith only [b.pos.1,hA]
  have hfirst₀ := h₀.comparison z zero_lt_one hB norms hs data hj.le history
  have htread := p.top_read f A z hf hp hj hb ht ctrl data hT hA ha hworks hh history hfirst₀
  have hg := p.central_guard f A z hr hd hs hj hwide ha ctrl hf tests hh history hstage hreads htread
  obtain ⟨hl,hh'⟩ := lt_min_iff.mp hσ₀
  have hρ : 0 < 8*(2*z.σ) := by linarith only [z.decay]
  have hs₀ := hsight.mono fun _ h => h.1
  have hc₀ := p.central_read f A z hd hρ hl hh' hg hstd hs hj hwindows hs₀ data ha
    ctrl hf tests hh history hstage
  have hlow := p.low_read f A z hd hρ hl hh' hstd hs hj hwindows hs₀ data hwide ha ctrl hf tests hstage
  have hcut := p.cut_prices f A z hd hρ hl hh' hbox hsize hs hj hwindows hs₀ data hwide ha
    ctrl hf tests hh history hstage
  have hseg := (p.installed f A z J).end_segments φ W d B s m hB norms hs data z.pos hη
  obtain ⟨C',hC',htravel⟩ := p.travelled f A z hr hd hs hj ha ctrl hf tests hh history
    hstage hreads htread hp
  have hbase := p.base_registered f A z hd hs hj hwide ha ctrl hf tests hh history hstage
  have hclose := hmodes.fast hK hδ hκ hbase hinit htravel hC' hg hwide
  have hrapid := p.dual_reach f A z hrate hlevel hh' hs hJ₀ hJ hw₀.radius hwindows₂ data hseg
  have hcost := hclose.level hrate.rate hs hJ₀ hJ data hh'
  have hlift := hcost.lifts htravel hC' hlevel hs hJ₀ hJ hwindows₂ data
  have hadj := hlift.adjustments hs hJ₀ hJ hw₀.radius hwindows₂ data hseg
  let v := p.installed f A z J
  have hstart := h₀.first_start z
  have hclose' := v.close_on_band φ W d B s m big rfl hJ₀
    (by linarith only [hw₀.radius]) hJ (by linarith only [hw₀.radius])
    hs hB norms z.pos hη hgauge hworks' hri
  have hall (U : ℝ) (hU : 0 < U) :
      p.BandRegistered f A z J u U ∧ p.JointRecord f A z J u U ∧
      p.Visible f A z u U J ∧ p.Stable f A z u J U ∧ p.Changes f A z u J U := by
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
    have hedges := hside.edges hkeep hac hc hreal
    have hstable := hedges.visible_stable htop history hB hU hf hmount hadv.visible hs
      data hJ₀ b.pos.1 hJ (by linarith only [b.pos.1]) norms hη hstart hclose'
    have hchange := hstable.guarded_changes hB hU hmount hadv.visible
    have hjoint := hcont.record hstd ha ctrl hstage hf history hU hadv.visible hac hlow hchange
    have hband := p.band_registered f A z hU history hadv.visible hac hchange
    exact ⟨hband,hjoint,hadv.visible,hstable,hchange⟩
  have hpath : v.SinglePath u := by
    intro U hU
    obtain ⟨_,_,hv,_,hx⟩ := hall U hU
    exact ⟨r.outerCost,r.δ,r.c,r.outer_one,r.power,hr,r.rate,hv.complete hx hU history⟩
  have hsteps (U : ℝ) (hU : 0 < U) : v.DirectSteps φ W d B s m u U := by
    obtain ⟨_,_,hv,hstable,_⟩ := hall U hU
    exact hstable.direct hB hU hmount hpath hv.later
  have hacc := fun U (hU : 0 < U) => p.installed_exact f A z hB hU hmount hpath
  have hcont := v.direct_continuation φ W d B s m hα hα' z.decay z.pos history hsteps hacc
  exact ⟨hpath,(Trajectory.scheme (v.model φ (copy W 0)) φ (copy W 0) u).approximation_of_strips
    hcont.path.control.approximation,fun U hU =>
    ⟨(hall U hU).1,(hall U hU).2.1,hacc U hU⟩,hseg,p.courses f A hd hs hj hf tests hstage,
    hwide,κ,hκ,hreadout,hrapid⟩

end Batch
end Critical.Shield.Method.Vary
