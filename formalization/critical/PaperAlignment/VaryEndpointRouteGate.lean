import PaperAlignment.VaryEndpointRoute
import Critical.TransitGateSmall
import Critical.TransitJointLocal

/-! The same two consecutive states control the common low observation.
A canonical gauge may be chosen at the lower end after the strip. -/
noncomputable section
namespace Critical.Shield.Method.Vary.MatrixStart
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance varyEndpointRouteGateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath Shooting

open Trajectory (Rules)
open Reset (IncomingFacts)
variable {f : VaryEndpoint.Frame} {b : MassBox φ}
  {A H R : ℝ} {k n : ℕ} {r : Rules}


variable {α T : ℝ} {ι : Type*} {l : Filter ι} {x : ι → VaryEndpoint.Frame} {u : ℝ}
  {w : PAM4D.Grid 4 → ℂ} {ε : ℝ}



namespace Walk
open Trajectory.Chart
variable {p : Walk W m B f b k} {z : ℝ} {j : ℕ} {ρ : ℝ} {rates : Contact.Rates}

theorem Control.route_gates (h : p.Control J A H r)
    (hn : n < f.i.last+1-k) (hs : p.Stem J A r n z)
    (hnarrow : Narrow β H (f.i.stopLength (n+1)) r) :
    ∀ j < (p.run.chain n hn).n, ∀ t ∈ (p.run.chain n hn).arc j,
      GateState W φ m B J b.B (f.i.stopLength n) (-t)
        ((p.run.chain n hn).piece (p.state n z) j t) := by
  obtain ⟨ha,s,hs⟩ := hs
  have he := f.i.stop_separation h.length (show n ≤ f.i.last by omega)
  have hp := (p.run.gauge n hn).pos
  have hw := h.tests n hn
  have hf := h.follows n hn
  obtain ⟨F,hF⟩ := hw.mean.signals hw.tube hf hw.incoming h.beta he.2 h.size h.rate hs
    (hw.pair he.1 he.2 _ hf s _ _ hs)
  have hlt : f.i.stopLength (n+1) < f.i.stopLength n := by linarith only [he.1,hp]
  have hh := hF.tests hw.tube hf h.beta he.2 hlt (p.run.gauge n hn)
  exact fun _ hj _ ht => hh.gate_at hw.ready hf he.1 he.2 h.clock ha hw.gain hnarrow hj ht

theorem Control.route_open (h : p.Control J A H r) (hn : n < f.i.last+1-k)
    (hs : p.Stem J A r n z)
    {H₀ : ℝ} (hH₀ : H ≤ H₀)
    (hg : GateStage W φ m B J b.B A H₀ (f.i.stopLength (n+1)) r)
    (hρ : 0 < ρ) (hβ : ρ < β/120)
    (hd : Descent.DecayWindow β ρ (f.i.stopLength (n+1)) r)
    (hpos : 0 < f.i.stopLength n)
    (hu : ActivePoint φ W q.half.half m.half.half B R rates
      (record hpos (p.state n z)))
    (hH : rates.height φ (β/2/2) R ≤ b.B/10) :
    ∀ w : Gauge W φ m B (f.i.stopLength (n+1)),
      Descent.HeldAt W φ m B J b.B (f.i.stopLength (n+1)) (f.i.stopLength n)
        (p.state n z) (w.mark (p.state (n+1) z)) ρ := by
  intro w
  have he := f.i.stop_separation h.length (show n ≤ f.i.last by omega)
  obtain ⟨V,hV,hcost⟩ := hd
  have hgates := h.route_gates hn hs (fun h₀ h₁ h₂ => hg.narrow h₀ h₁ (h₂.trans hH₀))
  have hlo := (h.land hn hs).2.1
  rw [p.next hn] at hlo ⊢
  exact (hg.window.arrival hg.links hg.rays hV hρ hβ hcost (h.follows n hn)
    (by linarith only [he.1,hg.window.positive]) he.2
    (fun j hj u hu => (hgates j hj u hu).safe) w (hg.works w) h.wide hlo hu hH).2

theorem Control.route_held (h : p.Control J A H r)
    (hj : k ≤ j) (hl : j+1 < f.i.last) (hz : (p.plan A).Safe z)
    {H₀ : ℝ} (hH₀ : H ≤ H₀)
    (hg : GateStage W φ m B J b.B A H₀ (Critical.scale j) r)
    (hρ : 0 < ρ) (hβ : ρ < β/120)
    (hd : Descent.DecayWindow β ρ (Critical.scale j) r)
    (hu : ActivePoint φ W q.half.half m.half.half B R rates (p.routePoint z (j+1)))
    (hH : rates.height φ (β/2/2) R ≤ b.B/10) :
    ∀ w : Gauge W φ m B (Critical.scale j),
      Descent.HeldAt W φ m B J b.B (Critical.scale j) (Critical.scale (j+1))
        (p.routeState z (j+1)) (w.mark (p.routeState z j)) ρ := by
  let n := f.i.last-j
  have hn : n < f.i.last+1-k := by unfold n;omega
  have hh : f.i.last-(j+1)+1 = n := by unfold n;omega
  have hlo : f.i.stopLength (n+1) = Critical.scale j := Batch.dyadic_index (by omega)
  have hhi : f.i.stopLength n = Critical.scale (j+1) := by rw [← hh,Batch.dyadic_index hl]
  have hs := h.stem (Nat.le_of_lt hn) hz.1 (fun i hi => hz.2 i (hi.trans (Nat.le_of_lt hn)))
  unfold routePoint routeState at hu
  rw [hh] at hu
  have hpos : 0 < f.i.stopLength n := hhi.symm ▸ scale_pos (j+1)
  have ha : ActivePoint φ W q.half.half m.half.half B R rates
      (record hpos (p.state n z)) := by
    exact (show ∀ {N : ℝ} (hN : 0 < N), N = Critical.scale (j+1) →
      ActivePoint φ W q.half.half m.half.half B R rates
        (record hN (p.state n z)) from by intro N hN hE; subst N; exact hu) hpos hhi
  rw [← hlo] at hg hd
  have h' := h.route_open hn hs hH₀ hg hρ hβ hd hpos ha hH
  unfold routeState
  rw [hh,← hlo,← hhi]
  exact h'

end Walk
end Critical.Shield.Method.Vary.MatrixStart
