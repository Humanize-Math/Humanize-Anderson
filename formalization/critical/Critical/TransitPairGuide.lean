import Critical.TransitLensActual
import Critical.TransitPairSegments
import Critical.PathShooting

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitPairGuideInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



variable {p f A z} {rates : Contact.Rates} {e : TailRange} {C : ℝ}
  [StandardBorelSpace Ω] [Nonempty Ω]

theorem pair_guide (r : Rules) (hr : r.δ < 1/4) (hu : 2*d.s.β ≤ 1)
    (hu' : d.s.β ≤ 1/100000000) (hd : d.s.β ≤ 10*s.δ)
    (hB : 0 < B) (norms : Collar.normalized m)
    (hs : Chart.SeedRange φ (Seed.copy W 0) d.s.β 2 B)
    (u : ℝ) (b : MassBox φ) (hj : b.M < J) (hm : massPrice φ B b.B < J)
    (hJ₀ : 1 ≤ J) (hJ : Half.threshold φ 2 B ((3/2)*b.B) < J-1)
    (hclip₁ : Alarm.OffBall.Clipping W φ (Gauge.crudePrice m.half + 2) (B/2))
    (hcore₁ : ∀ᶠ H in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop, Gauge.Core W φ m.half B J H N)
    (hsup : ∀ᶠ N in atTop, ∀ v : Gauge W φ m.half B N, v.Supplied)
    (hlevel : Gauge.LevelWindows W φ m B b.B)
    (hprof : m.Profiles) (hbox : Outer.threshold φ + 1 ≤ b.M)
    (hsize : ScanSize φ d.s.β rates b.B)
    (hgain : ∀ᶠ N in atTop, Gain W φ m B J b.B A N r)
    (hworks : ∀ᶠ N in atTop, ∀ w : Gauge W φ m B N, w.Works J b.B)
    (hwindows : ∀ᶠ N in atTop, GateWindow W φ m B J b.B N)
    (hwindows₂ : ∀ᶠ N in atTop, GateWindow W φ m B J (2*b.B) N)
    (hrays : ∀ᶠ N in atTop, GateRays W φ m B J b.B N r)
    (hhalf : ∀ᶠ N in atTop, GateWindow W φ m.half B J b.B N)
    (hsight : ∀ᶠ N in atTop, GateSight W φ m B J b.B N r ∧ GateSight W φ m.half B J b.B N r)
    (data : Tilt.Data W φ m 2 B J (4*(2*b.B)) rates e (|m.badRate|+12))
    (hA : 4*(2*b.B) ≤ A)
    (hlens : LensWindow W φ m B J b.B α r)
    (hsing : ∀ᶠ N in atTop, SingleReading W φ m B J b.B N r C) :
    ∀ᶠ k in atTop, ∀ p : Batch W φ m B r k, p.Standard →
      ∀ f : ∀ i, Option (Launch W i b), MeasuredFamily W φ m u B J A b f →
        p.SignalTests u J A f → p.Reached u J A f → (∀ v, p.Mounted v u J A f) →
        30/d.s.β ≤ scale k → Control W φ m 2 B J b.B A k →
        ∀ z : Transit, 8*r.accumulated ≤ z.D →
          PairSegments W φ m B J b.B r z → p.GuidedTests f A z rates u J := by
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
  exact h.guided hr hu hu' hJ₀ hJ hd hB norms hclip₁ hcore₁ hsup hlevel hprof hbox hsize hs hj hm hgain hworks hwindows hwindows₂ hrays hhalf hsight
    (fun N hN => hD' N (hk.trans hN)) data hA ctrl hf tests
    history hstd hh ht hmount (htop p f hf tests history z hz) (hfull p f hf tests z hz)
    (hreads p f hf tests)
    (houter p f hf tests) (hsites p f hf tests) hD hreal

end Batch
end Critical.Shield.Method.Vary
