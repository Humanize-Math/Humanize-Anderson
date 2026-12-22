import PaperAlignment.CommonSegmentStrip

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonSegmentStripLawFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem strip_terminal_bands
    (hn : 0 < N) (hz : 0 < Z) (hD : Meter.shellConstant ≤ D₀)
    (hr : Meter.Regular (v.chartStage j₁ ∘ f₁) (t₁) (a₁) M I C) (hu : u ∈ Ioo (0:ℝ) 1)
    (hs : Meter.SegmentSafe ((v.chartStage j₁ ∘ f₁) u) (t₁) (a₁) m₀ V)
    (h : Meter.SegmentBandBounds law₀ ((v.gridPhase j₁ ∘ f₁) u) (t₁) (a₁) m₀
      (Meter.pulse (v.gridPhase j₁ ∘ f₁) (t₁) (a₁) u) N (N^ξ) (N^(2*ξ)*(Z/N))) :
    Nonempty (StripBands μ₀ (v.stripTable y p z c k i u) (a₁) m₀ Z N D₀ ξ) := by
  apply StripBands.of_terminal hn hz hD
  obtain ⟨he,ht⟩ := v.strip_terminal_data p z y c k i
  simp only [stripTable,he,ht]
  exact v.chart_restore_bands j₁ (f₁) hr hu hs hn h

theorem strip_terminal_finish
    (hr : Meter.Regular (v.chartStage j₁ ∘ f₁) (t₁) (a₁) M I C) (hu : u ∈ Ioo (0:ℝ) 1)
    (h : Meter.Finish law₀ ((v.gridPhase j₁ ∘ f₁) u) (t₁) (a₁) U
      (Meter.pulse (v.gridPhase j₁ ∘ f₁) (t₁) (a₁) u) Z N d η H) :
    let S := v.stripTable y p z c k i u
    Meter.Finish μ₀ (S.d S.n) (S.t S.n) (a₁) U (S.P S.n) Z N d η H := by
  obtain ⟨he,ht⟩ := v.strip_terminal_data p z y c k i
  simp only [stripTable,he,ht]
  exact v.chart_restore_finish j₁ (f₁) hr hu h

#print axioms strip_terminal_bands
#print axioms strip_terminal_finish
end Gauge
end Critical.Shield.Method.Vary
