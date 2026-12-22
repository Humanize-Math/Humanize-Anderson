import Critical.TransitArcScalarReadoutPath
import Critical.TangentDuoRotating
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcScalarPathFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Cubic.Feed (endPrice traceBudget)

theorem SensorSetup.path_under_rows {u : ℝ} (h : SensorSetup W φ m B K u)
    (hcover : RestartCover W φ m B K) (hwidth : frozenWidth W φ m B zero_lt_one K ≤ m.C)
    (hsc : Alarm.Selection.Screens W φ m 2 B (crudePrice m+13))
    (hB : 0 < B) (family : Alarm.Family m)
    (hnorm : Collar.normalized m) (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) (hd : DecisionJets W φ m B) :
    ∃ c : ℝ, 0 < c ∧ c ≤ β/32 ∧ ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ U : ℝ, 0 ≤ U ∧
    ∀ θ M : ℝ, 0 < θ → θ ≤ 1/5000000000 →
    ∃ F : ℝ, 160 ≤ F ∧ ∀ C f d₀ : ℝ, 1 ≤ C → Reading.charge ≤ C → 0 < f → f ≤ c → F ≤ d₀ →
    ∀ C₀ ξ H δ : ℝ, 0 ≤ C₀ → Meter.LeadingBounds ξ →
      Meter.LeadingBounds H → 2*ξ ≤ β*H → 0 ≤ δ → δ < 1/200 →
    ∀ᶠ N in atTop, ∀ {A D₀ σ u₀ r v : ℝ} {s : Gauge W φ m B A}
      {b : ℝ → State} {L : Coordinates.Kinetic}
      (d : Board s (-A,b r,0) N θ M) (p : FlatBoard d.room.self_of_nhds θ D₀),
      d.DecisionSignals → d.SensorLine → |D₀| ≤ A →
      PathInputs W φ m B J R f d₀ N A hβ →
      MeanPath.Interior (s.sample (b r)) P R u₀ → Trajectory.Body.Safe β J A (b r) →
      ‖kinetic (b r)‖ ≤ Tangent.Origin.root N/N →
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
        d.ActualRows p e a C₀ (endCharge C₀ R U) H → d.Fluctuations p e a) →
      d.room.self_of_nhds.PathProbes e r₀ N σ f d₀ ∧ early σ ∧ late σ ∧
      Cubic.Feed.Scalar.RotatingSize N H (scalarFactor C₀ R U) 106 ∧
      d.room.self_of_nhds.TraceBound e r₀ N σ (scalarFactor C₀ R U) ∧
      d.room.self_of_nhds.EndRates e r₀ N σ (endCharge C₀ R U) ∧
      ∀ y ∈ Icc (-A/100) (-(2*β)*A),
        d.room.self_of_nhds.RotatingRemainders e L r₀ y N σ (scalarFactor C₀ R U) 106 := by
  obtain ⟨c,hc,hc',hf⟩ := h.path_under_spun_fluctuations hcover hwidth hsc hB family hnorm hT hh hδ hβ hg hd
  refine ⟨c,hc,hc',?_⟩
  filter_upwards [hf,eventually_ge_atTop (0:ℝ)] with R hf hR
  filter_upwards [hf,scalar_controls W φ m family hB hT hβ hR] with J hf hw
  obtain ⟨U,hU,hw⟩ := hw
  refine ⟨U,hU,?_⟩
  intro θ M hθ hθ'
  obtain ⟨F,hF,hf⟩ := hf θ M hθ hθ'
  refine ⟨F,hF,?_⟩
  intro C f d₀ hC hc₀ hpf hfc hfd C₀ ξ H δ hC₀ hξ hH hξH hδ₀ hd'
  have hK := endCharge_nonneg hC₀ hR hU
  filter_upwards [hf C f d₀ hC hc₀ hpf hfc hfd C₀ _ ξ H δ hC₀ hK hξ hH hξH hδ₀ hd',
      hw C₀ hC₀ f hpf (hfc.trans hc') d₀ (by linarith only [hF,hfd]),
      Cubic.Feed.Scalar.RotatingSize.eventually H (scalarFactor_large C₀ R U)
        (by norm_num : (0:ℝ) ≤ 106)] with N hf hw hsize
  intro A D₀ σ u₀ r v s b L d p hsig hline hD₀ hpath hi hx hsmall fr hs hL hmass hsl
    e r₀ X Y S early late hpay hsteps
  have w := hw A d.fit.low hpath
  have hprob := hf d p hsig hline hD₀ hpath hi hx fr (v:=v) (L:=L) hs hL hmass hsl hpay
  have hready : d.room.self_of_nhds.PathProbes e r₀ N σ f d₀ ∧ early σ ∧ late σ := by
    apply hprob
    intro a ha hearly hlate hprobes hL' hm' hl'
    have hrow := hsteps a ha hearly hlate hprobes hL' hm' hl'
    have he := (enlarged_direction hs ha.le hmass hL hsl).2.2.2
    have hc := hpay.mono (mul_le_mul_of_nonneg_left ha.le hC₀)
    have hread := w.read d.fit hi hx fr (hs.trans ha) hL' hl' hm'
    rw [he] at hread
    obtain ⟨_,hr,ht⟩ := hread hc hsmall hprobes
    exact ⟨⟨_,_,hsize,hr⟩,ht,hrow⟩
  obtain ⟨hprobe,hearly,hlate⟩ := hready
  obtain ⟨ht,hr,hend⟩ := w.read d.fit hi hx fr hs hL hsl hmass hpay hsmall hprobe
  refine ⟨hprobe,hearly,hlate,hsize,ht,hend,?_⟩
  intro y hy n hn z hz hu
  have q₀ : s.Shot (-(2*β)*A) := s.strip_shot (by linarith only [hy.1,hy.2,s.pos])
    (by linarith only [mul_pos q.beta s.pos])
  exact hr n ⟨hn.1,hn.2.trans (s.grid.first_le (hy.2.trans q₀.arc.2))⟩ z hz ⟨hu.1,hu.2.trans hy.2⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
