import Critical.TransitGateCourse

/-! A recovered strip may be traversed forward from an active
upper point or backward from a small lower reading. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitGateFollowInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath Shooting
open Trajectory (Rules)
namespace Descent
variable {i : Cutoff} {b : MassBox φ} {t : Launch W i b} {A H : ℝ} {k n : ℕ}
    {r : Rules} {p : Descent W φ m B i k}



variable {ρ : ℝ} {a : ℝ}


open Trajectory.Chart

def DecayWindow (β ρ N : ℝ) (r : Rules) : Prop :=
  ∃ V, GateBudget β N V r ∧
    ∀ l : ℕ, (l:ℝ) ≤ r.K*N^5 → (l:ℝ)*(V*(N+1)) ≤ Real.exp (-ρ*N)/32

def HeldAt (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N L : ℝ) (x : State) (ζ ρ : ℝ) : Prop :=
  GateTip W φ m B J R N L x ζ ∧
    ∀ g : Gauge W φ m.half B L, |g.meter L x (-β*N)-ζ| ≤ Real.exp (-ρ*N)/8

namespace GateCourse
variable (h : p.GateCourse t A J H r) (hn : n < i.last+1-k)
  (hρ : 0 < ρ) (hβ : ρ < β/120)
  (hd : DecayWindow β ρ (i.stopLength (n+1)) r)
  (hz : Arrived t p.observations A n {a})
include h hρ hβ hd hz

theorem from_upper {D : ℝ} {rates : Contact.Rates} (ha : 6*b.B ≤ A)
    (hc : 0 < i.stopLength n)
    (hx : ActivePoint φ W q.half.half m.half.half B D rates (record hc (p.body n a)))
    (hH : rates.height φ (β/2/2) D ≤ b.B/10) :
    let w := p.gauge n hn
    |w.stopped b.B A (p.body (n+1) a)| ≤ b.B ∧
    HeldAt W φ m B J b.B (i.stopLength (n+1)) (i.stopLength n) (p.body n a)
      (w.mark (p.body (n+1) a)) ρ := by
  intro w
  have g := h.stages n hn
  obtain ⟨hl,hr⟩ := i.stop_separation h.size (show n ≤ i.last by omega)
  obtain ⟨V,hV,hcost⟩ := hd
  obtain ⟨hs,hg⟩ := h.state hn hz
  rw [p.next hn] at hs ⊢
  exact g.window.arrival g.links g.rays hV hρ hβ hcost (h.follows n hn)
    (by linarith only [hl,g.window.positive]) hr (fun j hj u hu => (hg j hj u hu).safe)
    w (g.works w) ha hs hx hH

theorem from_lower
    (hw : (p.gauge n hn).Ridge J b.B A)
    (hu : |(p.gauge n hn).stopped b.B A (p.body (n+1) a)| ≤ 21/50*b.B) :
    HeldAt W φ m B J b.B (i.stopLength (n+1)) (i.stopLength n) (p.body n a)
      ((p.gauge n hn).mark (p.body (n+1) a)) ρ := by
  have g := h.stages n hn
  obtain ⟨hl,hr⟩ := i.stop_separation h.size (show n ≤ i.last by omega)
  obtain ⟨V,hV,hcost⟩ := hd
  obtain ⟨hs,hg⟩ := h.state hn hz
  rw [p.next hn] at hs hu ⊢
  exact g.window.trace g.links g.rays hV hρ hβ hcost (h.follows n hn)
    (by linarith only [hl,g.window.positive]) hr hg (g.works _) hw hs hu

end GateCourse
end Descent
end Critical.Shield.Method.Vary
