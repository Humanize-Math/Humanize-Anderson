import Critical.TransitWideChords
import Critical.TransitLensClose

/-! Transport the two upper readings to the cut before applying the return argument. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitWideSegmentsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def WideSegments (u J : ℝ) : Prop :=
  let v := p.installed f A z J
  let align := v.align φ W d B s m
  let R := (3/2)*b.B
  let T := 4*(2*b.B)
  z.η < 1/512 ∧
  (∃ σ : ℝ, 0 < σ ∧ ∀ U : ℝ, 0 < U →
    p.BandSides f A z u J R U ∧
    v.OffModes φ W d B s m (v.radialChoice d B s)
      (Half.Domain W φ m 2 B J T) align u U σ) ∧
  p.WideChords f A z rates u J


variable {p f A z} {rates} {e : TailRange} {C : ℝ}
  [StandardBorelSpace Ω] [Nonempty Ω]

theorem wide_guide (r : Rules) (hr : r.δ < 1/4) (hu : 2*d.s.β ≤ 1) (hd : d.s.β ≤ 10*s.δ)
    (hB : 0 < B) (norms : Collar.normalized m)
    (hs : Chart.SeedRange φ (Seed.copy W 0) d.s.β 2 B)
    (u : ℝ) (b : MassBox φ) (hj : b.M < J) (hm : massPrice φ B b.B < J)
    (hprof : m.Profiles) (hbox : Outer.threshold φ + 1 ≤ b.M)
    (hsize : ScanSize φ d.s.β rates b.B)
    (hgain : ∀ᶠ N in atTop, Gain W φ m B J b.B A N r)
    (hworks : ∀ᶠ N in atTop, ∀ w : Gauge W φ m B N, w.Works J b.B)
    (hwindows : ∀ᶠ N in atTop, GateWindow W φ m B J b.B N)
    (hwindows₂ : ∀ᶠ N in atTop, GateWindow W φ m B J (2*b.B) N)
    (hrays : ∀ᶠ N in atTop, GateRays W φ m B J b.B N r)
    (hsight : ∀ᶠ N in atTop, GateSight W φ m B J b.B N r)
    (data : Tilt.Data W φ m 2 B J (4*(2*b.B)) rates e (|m.badRate|+12))
    (hA : 4*(2*b.B) ≤ A)
    (hlens : LensWindow W φ m B J b.B α r)
    (hsing : ∀ᶠ N in atTop, SingleReading W φ m B J b.B N r C) :
    ∀ᶠ k in atTop, ∀ p : Batch W φ m B r k, p.Standard →
      ∀ f : ∀ i, Option (Launch W i b), MeasuredFamily W φ m u B J A b f →
        p.SignalTests u J A f → p.Reached u J A f → (∀ v, p.Mounted v u J A f) →
        30/d.s.β ≤ scale k → Control W φ m 2 B J b.B A k →
        ∀ z : Transit, 8*r.accumulated ≤ z.D →
          p.WideSegments f A z rates u J → p.GuidedTests f A z rates u J := by
  obtain ⟨D,hD,hreal⟩ := hlens
  have hg := gate_gauges m hd hs
  obtain ⟨D',hD'⟩ := eventually_atTop.mp
    (gate_stage r hr hu hd (b.pos.2.1.trans hj) b.pos.1 hm hg hgain hworks hwindows hrays (4+2*|u|))
  have htop := sound_top r hr hu u hg b hj hm hgain data (by linarith only [b.pos.1]) hA
  filter_upwards [htop,full_top r hr hu u hg b hj hm hgain,retained_reads r hr hu u hg b hj hm hgain,
    outer_reads r hr hu u hg b hj hm hgain hsing,retained_sites r hr hu u hg b hj hm hgain,
    scale_tendsto.eventually (eventually_ge_atTop D')]
    with k htop hfull hreads houter hsites hk p hstd f hf tests hh hmount ht ctrl z hz h
  have history := (hh.continues (p.stamped f A z J)).shooting hf
    (by linarith only [b.pos.1,hA]) hu ht ctrl
  have hfull' := hfull p f hf tests z hz
  have hstage := fun N (hN : scale k ≤ N) => hD' N (hk.trans hN)
  obtain ⟨hl,hh'⟩ := lt_min_iff.mp h.2.2.1
  have hcut := p.cut_prices f A z hd (by linarith only [z.decay] : 0 < 8*(2*z.σ)) hl hh'
    hbox hsize hs hj hwindows hsight data hfull' (by linarith only [b.pos.1,hA])
    ctrl hf tests hh history hstage
  have hh₀ : p.SegmentTests f A z rates u J := ⟨h.1,h.2.1,h.2.2.segment hcut⟩
  exact hh₀.guided hr hu hd hB norms hprof hbox hsize hs hj hm hgain hworks hwindows hwindows₂ hrays
    hstage data hA ctrl hf tests
    history hstd hh ht hmount (htop p f hf tests history z hz) hfull'
    (hreads p f hf tests)
    (houter p f hf tests) (hsites p f hf tests) hD hreal

end Batch
end Critical.Shield.Method.Vary
