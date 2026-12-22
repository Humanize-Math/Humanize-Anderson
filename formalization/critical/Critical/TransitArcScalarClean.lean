import Critical.TransitArcScalarBoard
import Critical.TransitArcScalarInputs
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcScalarCleanFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem SensorSetup.scalar_path {u : ℝ} (h : SensorSetup W φ m B K u)
    (hcover : RestartCover W φ m B K) (hwidth : frozenWidth W φ m B zero_lt_one K ≤ m.C)
    (hsc : Alarm.Selection.Screens W φ m 2 B (crudePrice m+13))
    (hB : 0 < B) (family : Alarm.Family m)
    (hnorm : Collar.normalized m) (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) (hd : DecisionJets W φ m B) :
    ∃ c : ℝ, 0 < c ∧ c ≤ β/32 ∧ ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ U : ℝ, 0 ≤ U ∧
    ∀ θ M : ℝ, 0 < θ → θ ≤ 1/5000000000 →
    ∃ F : ℝ, 160 ≤ F ∧ ∀ C₀ ≥ (0:ℝ), ∀ᶠ H in atTop,
    ∀ f d₀ : ℝ, 0 < f → f ≤ c → F ≤ d₀ →
    ∀ᶠ N in atTop, ∀ {A D₀ σ u₀ r v : ℝ} {s : Gauge W φ m B A}
      {b : ℝ → State} {L : Coordinates.Kinetic}
      (d : Board s (-A,b r,0) N θ M) (p : FlatBoard d.room.self_of_nhds θ D₀),
      d.DecisionSignals → d.SensorLine → |D₀| ≤ A →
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
      (PathInputs W φ m B J R f d₀ N A hβ → ∀ a > σ, early a → late a →
        d.room.self_of_nhds.PathProbes e r₀ N a f d₀ →
        ‖(σ/a) • L‖ ≤ 1 → cellMassSpeed A N J a b r → |a⁻¹*v| ≤ 800/Real.sqrt N →
        d.ActualRows p e a C₀ (endCharge C₀ R U) H → d.Fluctuations p e a) →
      d.room.self_of_nhds.PathProbes e r₀ N σ f d₀ ∧ early σ ∧ late σ ∧
      Cubic.Feed.Scalar.RotatingSize N H (scalarFactor C₀ R U) 106 ∧
      d.room.self_of_nhds.TraceBound e r₀ N σ (scalarFactor C₀ R U) ∧
      d.room.self_of_nhds.EndRates e r₀ N σ (endCharge C₀ R U) ∧
      ∀ y ∈ Icc (-A/100) (-(2*β)*A),
        d.room.self_of_nhds.RotatingRemainders e L r₀ y N σ (scalarFactor C₀ R U) 106 := by
  obtain ⟨c,hc,hc',hf⟩ := h.path_under_rows hcover hwidth hsc hB family hnorm hT hh hδ hβ hg hd
  refine ⟨c,hc,hc',?_⟩
  filter_upwards [hf,eventually_ge_atTop (0:ℝ)] with R hf hR
  filter_upwards [hf,path_inputs W φ m family hB hT hβ hR] with J hf hw
  obtain ⟨U,hU,hf⟩ := hf
  refine ⟨U,hU,?_⟩
  intro θ M hθ hθ'
  obtain ⟨F,hF,hf⟩ := hf θ M hθ hθ'
  refine ⟨F,hF,?_⟩
  intro C₀ hC₀
  obtain ⟨ξ,hξ⟩ := Meter.leading_bounds.exists
  filter_upwards [Meter.leading_bounds,eventually_ge_atTop (2*ξ/β)] with H hH hξH
  have hh : 2*ξ ≤ β*H := by rw [mul_comm β H]; exact (div_le_iff₀ q.beta).mp hξH
  intro f d₀ hpf hfc hfd
  let C := max 1 Reading.charge
  filter_upwards [hf C f d₀ (le_max_left _ _) (le_max_right _ _) hpf hfc hfd
    C₀ ξ H 0 hC₀ hξ hH hh le_rfl (by norm_num),
    hw f hpf (hfc.trans hc') d₀ (by linarith only [hF,hfd])] with N hf hw
  intro A D₀ σ u₀ r v s b L d p hsig hline hD₀ hi hx hsmall fr hs hL hmass hsl
    e r₀ X Y S early late hpay hsteps
  have hh₀ := hw A d.fit.low
  exact hf d p hsig hline hD₀ hh₀ hi hx hsmall fr (v:=v) (L:=L) hs hL hmass hsl hpay
    (hsteps hh₀)

end Board
end Gauge
end Critical.Shield.Method.Vary
