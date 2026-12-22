import Critical.TransitGateBounds
import Critical.TransitGateLanding

/-! Derive all new marks, including the two separate marks at the
incomplete first strip, from one non-exit event. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitScanTopInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 480000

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

open Trajectory.Chart MeanPath




variable {rates : Contact.Rates} {u : ℝ}

def ScanSize (φ : UnitTorusMollifier) (β : ℝ) (rates : Contact.Rates) (R : ℝ) : Prop :=
  rates.height φ (β/2/2) (Outer.threshold φ + 1) + 1 ≤ R ∧
  rates.height φ (β/2/2) (Outer.threshold φ + 1) ≤ R/10

theorem scan_size (φ : UnitTorusMollifier) (β : ℝ) (rates : Contact.Rates) (hb : 0 < B) :
    ∀ᶠ R in atTop, ∀ b : MassBox φ, b.clip = B → b.B = R →
      Outer.threshold φ + 1 ≤ b.M ∧ ScanSize φ β rates b.B := by
  let H := rates.height φ (β/2/2) (Outer.threshold φ + 1)
  filter_upwards [mass_box_large φ (Outer.threshold φ+1) hb,eventually_ge_atTop (H+1),
    eventually_ge_atTop (10*H)] with R hm hh ht b hc he
  subst R
  exact ⟨hm b hc rfl,hh,by change H ≤ _;linarith only [ht]⟩

theorem scan_marks (hr : r.δ < 1/4) (hb : 2*d.s.β ≤ 1) (hd : d.s.β ≤ 10*s.δ)
    (hprof : m.Profiles) (hwide : Outer.threshold φ + 1 ≤ b.M)
    (hsize : ScanSize φ d.s.β rates b.B)
    (hs : Chart.SeedRange φ (Seed.copy W 0) d.s.β 2 B)
    (hj : b.M < J) (hm : massPrice φ B b.B < J)
    (hgain : ∀ᶠ N in atTop, Gain W φ m B J b.B A N r)
    (hworks : ∀ᶠ N in atTop, ∀ w : Gauge W φ m B N, w.Works J b.B)
    (hwindows : ∀ᶠ N in atTop, GateWindow W φ m B J b.B N)
    (hrays : ∀ᶠ N in atTop, GateRays W φ m B J b.B N r)
    (ha : 6*b.B ≤ A)
    (ctrl : Control W φ m 2 B J b.B A k)
    (hf : MeasuredFamily W φ m u B J A b f)
    (tests : p.SignalTests u J A f) :
    let v := p.installed f A z J
    ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u,
      ∀ x l, j ≤ l → l < i.last → v.valid i x (l+1) →
        v.Launches φ W s.half.half m.half.half i x (l+1) B (Outer.threshold φ + 1) rates →
        p.NewMark f A i x l := by
  intro v
  have hg := gate_gauges m hd hs
  have hstage := gate_stage r hr hb hd (b.pos.2.1.trans hj) b.pos.1 hm hg hgain hworks
    hwindows hrays (4+2*|u|)
  have ht : ∀ᶠ N in atTop, JumpTest W φ m B N := scan_jumps W φ m B hprof
  obtain ⟨N,hN⟩ := eventually_atTop.mp ht
  filter_upwards [eventually_ge_atTop k,scale_tendsto.eventually (eventually_ge_atTop N)]
    with j hk hlarge
  filter_upwards [hf,tests,Cutoff.length_tendsto.eventually (eventually_ge_atTop (1:ℝ)),
    Cutoff.length_tendsto.eventually hg,entry_valid b s.beta hj u,Seed.terminal_clock (u := u),
    (gate_limit u).eventually hstage,Cutoff.length_tendsto.eventually ht]
    with i ⟨t,he,hm⟩ hs' hi hv he' hc hst ht'
  intro x l hl hl' hprev hgo
  have hkl := hk.trans hl
  rcases Nat.eq_or_lt_of_le hl' with heq|hlt
  · change l+1 = i.last at heq
    rw [heq] at hgo
    obtain ⟨hbox,hact⟩ := top_active hgo hwide he'
    have hki := hkl.trans_lt hl'
    have hh := hm.initial_mark hv ((scale_mono hki.le).trans (i.dyadic hi).1)
      hsize.1 ha ctrl ht' hbox (he' x hbox) hact
    have hu := (hs' hi hki t he).landing hi (p.follows i hi hki) (by omega)
      hc.2 hst ha (hm.begins hv he') hbox hh hact hsize.2
    unfold NewMark
    rw [p.selected f A hi hki t he,show i.last-l=1 by omega]
    exact ⟨fun _ => ⟨hbox,hh⟩,hu⟩
  exact p.interior_mark f A z hi hkl hlt he hsize.1 ha ctrl
    (hN _ (hlarge.trans (scale_mono (Nat.le_succ_of_le hl)))) hprev hgo

end Batch
end Critical.Shield.Method.Vary
