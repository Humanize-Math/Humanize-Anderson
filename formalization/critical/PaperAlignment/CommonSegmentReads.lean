import PaperAlignment.CommonSegmentAccount
import Critical.TransitArcLegPulse

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonSegmentReadsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge

open Trajectory.Body.Link
variable {A R T D₀ l r L : ℝ} {p z : State} {v : Gauge W φ m B L}


open Secant.Mass OffBall


open LinearFlow LinearFlow.GridLine Coordinates
variable {m₀ : Coordinates.Kinetic} {C δ ξ ε H : ℝ} {Y₁ Y₂ : ℝ} {U₁ U₂ : Coordinates.Kinetic}
local notation "μ₀" => (supply P : Measure (Space Ω))


open TwoLoop.Physical TwoLoop.Return
open Trajectory.Chart (entries)
local notation "Input" => ℝ × State × State
variable {b x : State}



variable {c : ℝ → ℝ} {i k l₁ : ℕ} {t y : ℝ}


open Meter.Trace.Growth
local notation "I₀" => continuum

variable {S : Meter.Table (Space Ω)} {a U : Coordinates.Kinetic} {V d Z η : ℝ} {w₀ w₁ : Fast}
local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))



variable {M I : ℝ} {u : ℝ}
local notation "j₁" => v.grid.firstFace y
local notation "a₁" => chordAnchor p z k i
local notation "f₁" => secantPath p z c k i
local notation "t₁" => radiusTime y

theorem terminal_table_profile
    (hr : Meter.Regular (v.chartStage j₁ ∘ f₁) (t₁) (a₁) M I C) (hu : u ∈ Ioo (0:ℝ) 1)
    (U : Coordinates.Kinetic) (σ : ℝ) :
    let S := v.stripTable y p z c k i u
    let d := (v.gridPhase j₁ ∘ f₁) u
    let Q := Meter.pulse (v.gridPhase j₁ ∘ f₁) (t₁) (a₁) u
    Meter.primary law₀ d (t₁) (a₁) = Meter.primary μ₀ (S.d S.n) (S.t S.n) (a₁) ∧
    Meter.velocity law₀ d (t₁) (a₁) U Q σ =
      Meter.velocity μ₀ (S.d S.n) (S.t S.n) (a₁) U (S.P S.n) σ := by
  obtain ⟨he,ht⟩ := v.strip_terminal_data p z y c k i
  simp only [stripTable,he,ht]
  exact v.chart_profile j₁ (f₁) hr hu U σ

theorem terminal_reader
    (hr : Meter.Regular (v.gridPhase j₁ ∘ f₁) (t₁) (a₁) M I C) (ho : v.Observation y)
    (hx : ∀ t ∈ Icc (0:ℝ) 1, Inside L ((f₁) t))
    (hs : ∀ t ∈ Icc (0:ℝ) 1, ‖kinetic ((f₁) t)‖ ≤ β/1024) :
    ∀ᵐ u : ℝ, u ∈ Ioo (0:ℝ) 1 →
      let Q := Meter.pulse (v.gridPhase j₁ ∘ f₁) (t₁) (a₁) u
      (∀ᵐ z ∂law₀, HasDerivAt (fun t =>
        Meter.reaction ((v.gridPhase j₁ ∘ f₁) t) (t₁) (a₁) z) (Q z) u) ∧
      Nonempty (Meter.KernelReader W Q) ∧ Meter.Mark Q := by
  filter_upwards [hr.derivative (μ:=law₀)] with u h₀ hu Q
  refine ⟨h₀ hu,hr.estimates.choose_spec.reader_jet hu ?_ (h₀ hu),hr.marked hu⟩
  intro t h
  exact (v.room_end (hx t h) (hs t h)).kernelReader ho.bound (hr.safe _ h).origin

#print axioms terminal_table_profile
#print axioms terminal_reader
end Gauge
end Critical.Shield.Method.Vary
