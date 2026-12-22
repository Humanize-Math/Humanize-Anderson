import PaperAlignment.VaryCrossTwinBase
import Critical.FlightChecks

/-! Select one canonical batch without losing the pointwise comparison hypotheses. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance varyCrossTwinSelectFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {p f A z} {u : ℝ} {e : TailRange} [StandardBorelSpace Ω] [Nonempty Ω]
theorem twin_select (hr : r.δ < 1/4) (hb : 2*d.s.β ≤ 1)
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
    (hstage : ∀ᶠ N in atTop, GateStage W φ m B J b.B A (4+2*|u|) N r)
    (data : Tilt.Data W φ m 2 B J (4*(2*b.B)) rates e (|m.badRate|+12))
    (hA : 4*(2*b.B) ≤ A)
    (big : Tilt.Data W φ m 2 B J (4*(10*b.B)) rates e (|m.badRate|+12))
    (hworks' : ∀ᶠ N in atTop, ∀ w : Gauge W φ m B N, w.Works J (8*b.B))
    {H : ℝ} (hri : ∀ᶠ N in atTop, ∀ w : Gauge W φ m B N, w.Ridge J (8*b.B) H)
    (hα : 0 < α) (hα' : 20*α ≤ 1)
    (hlens : LensWindow W φ m B J b.B α r)
    {C : ℝ} (hsing : ∀ᶠ N in atTop, SingleReading W φ m B J b.B N r C)
    (hlocal : ∀ᶠ N in atTop, r.Local N)
    (hctrl : ∀ᶠ k in atTop, 30/d.s.β ≤ scale k ∧ Control W φ m 2 B J b.B A k)
    (hf : MeasuredFamily W φ m u B J A b f)
    (hsig : ∀ᶠ k in atTop, ∀ w : Batch W φ m B r k, w.canonical.SignalTests u J A f)
    (htests : TwinTests W φ m B J b.B r) :
    ∃ (k : ℕ) (p : Batch W φ m B r k) (z : Transit),
      8*(2*z.σ) < min (r.c/2) (d.s.β/120) ∧ p.TwinBase f A z J u := by
  obtain ⟨D,hD,hreal⟩ := hlens
  have hg := gate_gauges m hd hs
  obtain ⟨D',hD'⟩ := eventually_atTop.mp hstage
  have htop := sound_top r hr hb u hg b hj hm hgain data (by linarith only [b.pos.1]) hA
  have hreach := signal_reached r hr hb u hg b hj hm hgain
  have hgen := Batch.generate r hlocal hg
  have hfull := full_top r hr hb u hg b hj hm hgain
  have hreads := retained_reads r hr hb u hg b hj hm hgain
  have houter := outer_reads r hr hb u hg b hj hm hgain hsing
  have hsites := retained_sites r hr hb u hg b hj hm hgain
  obtain ⟨k,⟨w⟩,hsig,⟨ht,ctrl⟩,hreached,htop,hfull,hreads,houter,hsites,hk⟩ :=
    (hgen.and (hsig.and (hctrl.and (hreach.and (htop.and (hfull.and (hreads.and
      (houter.and (hsites.and (scale_tendsto.eventually (eventually_ge_atTop D'))))))))))).exists
  let p := w.canonical
  have tests := hsig w
  have hh := hreached p f hf tests
  have hmount := fun v => hh.mounted v hf (by linarith only [b.pos.1,hA]) hb ht ctrl
  obtain ⟨z,hz,hη,hσ⟩ := transit_choice r s
  have history := (hh.continues (p.stamped f A z J)).shooting hf
    (by linarith only [b.pos.1,hA]) hb ht ctrl
  have h : z.η < 1/512 ∧ 8*(2*z.σ) < min (r.c/2) (d.s.β/120) ∧
      TwinTests W φ m B J b.B r := ⟨hη,hσ,htests⟩
  exact ⟨k,p,z,hσ,twin_base h hr hb hu hJ₀ hJ hd hB norms hclip₁ hcore₁ hsup hlevel
    hbox hsize hs hj hm hgain hworks hwindows hwindows₂ hrays hsight
    (fun N hN => hD' N (hk.trans hN)) data hA ctrl hf tests history w.canonical_standard
    hh ht hmount (htop p f hf tests history z hz) (hfull p f hf tests z hz)
    (hreads p f hf tests) (houter p f hf tests) (hsites p f hf tests) big hg hworks' hri
    hα hα' hD hreal⟩

end Batch
end Critical.Shield.Method.Vary
