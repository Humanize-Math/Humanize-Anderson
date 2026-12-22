import Critical.TransitGatePartial
import Critical.TransitFaceLast
import Critical.TransitScanTop

/-! The remaining spatial tests can be evaluated on the returned
trajectory, after its shooting history has been recovered. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitScanChordsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 600000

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



def SegmentChords (rates : Contact.Rates) (u J : ℝ) : Prop :=
  let v := p.installed f A z J
  let T := 4*(2*b.B)
  8*(2*z.σ) < min r.c (d.s.β/120) ∧
  ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u,
    (v.plan i).Ready → ∀ x l, j ≤ l → l < i.last →
      (p.registered f A z J).valid i x (l+1) → v.Guard i x (l+1) →
      v.Launches φ W s.half.half m.half.half i x (l+1) B (Outer.threshold φ + 1) rates →
      p.Present f A i x l →
          v.ShortClock (v.point (l+1) (v.record i x (l+1))) →
          v.PartialChord φ W d B s m J T i x l


variable {p f A z} {u : ℝ} {rates : Contact.Rates}

theorem SegmentChords.chords (h : p.SegmentChords f A z rates u J)
    (hr : r.δ < 1/4) (hb : 2*d.s.β ≤ 1) (hd : d.s.β ≤ 10*s.δ)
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
    (tests : p.SignalTests u J A f)
    (hlast : ∀ᶠ i in Cutoff.approach u, ∀ x,
      (p.installed f A z J).Launches φ W s.half.half m.half.half i x i.last B
        (Outer.threshold φ + 1) rates →
      (p.installed f A z J).LastSegment φ W d B s m J (4*(2*b.B)) i x)
    (hread : p.InteriorRead f A z rates u J) :
    p.ReturnChords f A z rates u J := by
  have hh := p.scan_marks f A z hr hb hd hprof hwide hsize hs hj hm hgain hworks hwindows
    hrays ha ctrl hf tests
  filter_upwards [h.2,hh,hread] with j h₁ h₂ h₃
  filter_upwards [h₁,h₂,hlast,h₃] with i htest hmark hlst hprice
  intro hready x l hl hv hprev hg hgo
  refine ⟨hmark x l hl hv hprev.1 hgo,fun hp hc =>
    ⟨(htest hready x l hl hv hprev hg hgo hp hc).chord
      (fun h => hprice _ _ hl h hprev.1 hgo hp hc) hv,?_⟩⟩
  intro heq
  rw [heq] at hgo
  exact hlst x hgo

end Batch
end Critical.Shield.Method.Vary
