import Critical.TangentDuoMaximum

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoCentersFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1240000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}



variable {h : s.Room w} {D₀ : ℝ}





open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {x : State} (d : Board s (-A,x,0) N θ M)

open Room LinearFlow
open Tangent.Match

/-- A common boundary argument for the two measured point laws. The
two scalar estimates are normalized by the trial height. -/
theorem SensorSetup.path_under_centers {u : ℝ} (h : SensorSetup W φ m B K u)
    (hcover : RestartCover W φ m B K) (hwidth : frozenWidth W φ m B zero_lt_one K ≤ m.C)
    (hsc : Alarm.Selection.Screens W φ m 2 B (crudePrice m+13))
    (hB : 0 < B) (family : Alarm.Family m)
    (hnorm : Collar.normalized m) (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) (hd : DecisionJets W φ m B) :
    ∃ c : ℝ, 0 < c ∧ c ≤ β/32 ∧ ∀ᶠ R in atTop, ∀ᶠ J in atTop,
    ∀ θ M : ℝ, 0 < θ → θ ≤ 1/5000000000 →
    ∃ F : ℝ, 160 ≤ F ∧ ∀ C f d₀ : ℝ, 1 ≤ C → Reading.charge ≤ C → 0 < f → f ≤ c → F ≤ d₀ →
    ∀ C₀ K₀ ξ H δ : ℝ, 0 ≤ C₀ → 0 ≤ K₀ → Meter.LeadingBounds ξ →
      Meter.LeadingBounds H → 2*ξ ≤ β*H → 0 ≤ δ → δ < 1/200 →
    ∀ᶠ N in atTop, ∀ {A D₀ σ u₀ r v : ℝ} {s : Gauge W φ m B A}
      {b : ℝ → State} {L : Coordinates.Kinetic}
      (d : Board s (-A,b r,0) N θ M) (p : FlatBoard d.room.self_of_nhds θ D₀),
      d.DecisionSignals → d.SensorLine → |D₀| ≤ A →
      PathInputs W φ m B J R f d₀ N A hβ →
      MeanPath.Interior (s.sample (b r)) P R u₀ → Trajectory.Body.Safe β J A (b r) →
      s.FreeLevel (b r) → 0 < σ → ‖L‖ ≤ 1 → cellMassSpeed A N J σ b r →
      |σ⁻¹*v| ≤ 800/Real.sqrt N →
      let e := arcDirection b r v (σ • L)
      let r₀ := Tangent.Radii.radius N A θ 0
      let X := readingVelocity r₀ (b r).2.1 e
      let Y := readingVelocity (Tangent.Radii.radius A A θ 0) (b r).2.1 e
      let S := N^(1/50:ℝ)
      let early := fun a => ∀ i ≤ Tangent.Radii.count N A θ, d.physicalReadings.D i X ≤ S*a
      let late := fun a => ∀ i ≤ p.grid.part.count, p.terminalRows.D i Y ≤ S*a
      s.TerminalControl (b r) e (C₀*σ) →
      (∀ a > σ, early a → late a →
        d.room.self_of_nhds.PathProbes e r₀ N a f d₀ →
        ‖(σ/a) • L‖ ≤ 1 → cellMassSpeed A N J a b r → |a⁻¹*v| ≤ 800/Real.sqrt N →
        d.room.self_of_nhds.ScalarRemainders e ((σ/a) • L) r₀ (-(2*β)*A) N a ∧
        d.room.self_of_nhds.EndRates e r₀ N a K₀ ∧ (d.ActualRows p e a C₀ K₀ H → d.CenterSteps p e C a)) →
      d.room.self_of_nhds.PathProbes e r₀ N σ f d₀ ∧ early σ ∧ late σ := by
  obtain ⟨c,hc,hc',hf⟩ := h.discrete_path hcover hwidth hsc hB family hnorm hT hh hδ hβ hg hd
  refine ⟨c,hc,hc',?_⟩
  filter_upwards [hf,eventually_ge_atTop (0:ℝ)] with R hf hR
  filter_upwards [hf,eventually_ge_atTop (0:ℝ)] with J hf hJ
  intro θ M hθ hθ'
  obtain ⟨F,hF,hf⟩ := hf θ M hθ hθ'
  refine ⟨F,hF,?_⟩
  intro C f d₀ hC hc₀ hpf hfc hfd C₀ K₀ ξ H δ hC₀ hK₀ hξ hH hξH hδ₀ hd'
  have hu : θ ≤ 1/5000 := by linarith only [hθ']
  obtain ⟨T,hT'⟩ := eventually_atTop.1 norm_kinetic_small
  filter_upwards [hf C f d₀ hC hpf hfc hfd,eventually_ge_atTop T,
    pair_thresholds hC hθ hu q.beta C₀ K₀ H J R,both_starts W φ m B J hβ hJ C,
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/50)).eventually
      (eventually_ge_atTop (100*C*(4*(1+C₀))))]
    with N hf hN hthr hfirst hm
  intro A D₀ σ u₀ r v s b L d p hsig hline hD₀ hpath hi hx fr hs hL hmass hsl
    e r₀ X Y S early late hpay hsteps
  have t := hthr _ d.fit.low
  have hkin := hT' A (hN.trans d.fit.low) hx
  have hband := coupling_band d.fit hx
  have hg' := (hpath.scalar hi hx fr d.fit).positive
  have hq : (b r).2.1^2 * N ≤ 64 := (mul_comm _ _).le.trans hband.2
  have hq' := (d.room.self_of_nhds.plate_strength (plate_at_base hx) d.fit).2.1
  have hge : d.room.self_of_nhds.data.g = (b r).2.1 :=
    (values d.room.self_of_nhds.pos (b r) d.room.self_of_nhds.inside).2.1
  rw [hge,le_div_iff₀ s.pos] at hq'
  have hrun : Through (s.sample (b r)) P (-β*A) (2*R) := by
    intro i hi' z ht _
    have hb := hi.bound i hi' z ht
    linarith only [hb,abs_nonneg (heightAt (s.sample (b r)) P i z)]
  let Q := fun a => d.room.self_of_nhds.PathProbes e r₀ N a f d₀
  have hS : 0 < S := Real.rpow_pos_of_pos (zero_lt_one.trans d.fit.positive) _
  refine Readings.paired_bound (r₁:=d.physicalReadings) (r₂:=p.terminalRows)
    (x₁:=X) (x₂:=Y) (j:=Tangent.Radii.count N A θ) (k:=p.grid.part.count)
    hs hS Q ?_ ?_
  · intro a ha h₁ h₂
    obtain ⟨hm',hL',hl',he⟩ := enlarged_direction hs ha hmass hL hsl
    have ha' := hs.trans_le ha
    have hw := hf d hsig hline (plate_grow hJ hx) t.first hg' hq (L:=(σ/a) • L) (v:=v) ha' hm' hL' hl'
    rw [he] at hw
    exact hw (fun i hi => (h₁ i hi).trans (enlarged_allowance d.fit.positive.le ha'.le))
      hrun p hD₀ (fun i hi => (h₂ i hi).trans (enlarged_allowance d.fit.positive.le ha'.le))
  intro a ha h₃ h₁ h₂
  have ha' := hs.trans ha
  obtain ⟨hm',hL',hl',he⟩ := enlarged_direction hs ha.le hmass hL hsl
  obtain ⟨herr,hend,hstep⟩ := hsteps a ha h₁ h₂ h₃ hL' hm' hl'
  have hk := d.actual_rows p hpath t hi hx fr hkin hband ha' hL' hm' hl' hJ hR hpf
    hC₀ hK₀ hδ₀ hd' hξ hH hξH
  let p₁ := (t.first.geometry d.fit hg' hq).budget t.first.ready
  have hseed := hfirst d p hi hx fr ha' hm' hL' hl' p₁ hC le_rfl
  rw [he] at hk hseed
  have hactual := hk (hpay.mono (mul_le_mul_of_nonneg_left ha.le hC₀)) h₃ herr hend
  exact (hstep hactual).contract hactual t hC hc₀ hg' hq hq' hm ha'
    hseed.1 hseed.2.1 hseed.2.2.1 hseed.2.2.2

end Board
end Gauge
end Critical.Shield.Method.Vary
