import Critical.TransitArcMeasuredSide

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance arcMeasuredPathsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000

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
variable {u : ℝ}
open Trajectory.Body.Link


open LinearFlow Gauge

variable {R T K δ κ L ξ D U : ℝ}

variable {γ : ℝ} {q : Plan γ} {e : Method q.setup}


variable {F : ℝ → State → Fast} {M N H V E ρ : ℝ}

theorem recorded_change (hi : 1 ≤ i.length) (hj : k ≤ j) (hl : j < i.last)
    (hc : ∀ t : Launch W i b, f i = some t →
      (p.run i hi (hj.trans_lt hl)).GateCourse t A J H r)
    (h : Span W φ m B J b.B r (scale j) F (allowance κ (scale j)))
    (hv : (p.registered f A z J).valid i x j) :
    RecordedChange W φ m B J b.B F j ((p.registered f A z J).record i x)
      (allowance κ (scale j)) := by
  have hp : p.Present f A i x j := hv.2
  obtain ⟨t,he,ha⟩ := hp hl
  obtain ⟨hl₀,hu,hd⟩ := p.arc_between A hi hj hl (hc t he) (ha _ _) h
    (by unfold allowance; positivity)
  obtain ⟨hw,hw'⟩ := p.arc_states f A z hi hj hl hv.1
  rw [← hw] at hl₀ hd
  rw [← hw'] at hu hd
  exact ⟨hl₀,hu,hd⟩

variable {p f A z}

theorem IntervalTests.paired (h : IntervalTests W φ m B J b.B r K δ κ)
    (hc : p.Courses f A J H u) (hK : 1 ≤ K) (hr : ρ ≤ 24*κ) :
    p.PairedStrips f A z J u K δ ρ := by
  intro D hD
  obtain ⟨j₀,h₀⟩ := eventually_atTop.mp
    ((h D hD).and (scale_tendsto.eventually (eventually_ge_atTop (1:ℝ))))
  filter_upwards [eventually_ge_atTop k,eventually_ge_atTop j₀] with j hk hj
  refine ⟨_,hc.and (Cutoff.length_tendsto.eventually (eventually_ge_atTop (1:ℝ))),?_⟩
  intro i hi i' hi' x x' n hn hl hl' hv hv' w y h₁ h₂
  obtain ⟨⟨F,ht⟩,hN⟩ := h₀ n (hj.trans hn)
  have hkn := hk.trans hn
  exact ht.compare hN hK hr
    (p.recorded_change f A z hi.2 hkn hl (hi.1 _ _) ht.travel hv)
    (p.recorded_change f A z hi'.2 hkn hl' (hi'.1 _ _) ht.travel hv') h₁ h₂

end Batch
end Critical.Shield.Method.Vary
