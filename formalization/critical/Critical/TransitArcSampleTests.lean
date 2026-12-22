import Critical.TransitArcMeasuredPairs

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance stripPairArcFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
local notation "State" => Trajectory.Body

open Trajectory (Rules Chart)

namespace Batch
variable {α B J : ℝ} {d : LocalPlan (α/2)} {s : Seed.Plan d.s.β} {m : Method s.setup}
  {r : Rules} {j : ℕ} {A A' : ℝ}

open Trajectory.Chart MeanPath
variable {u : ℝ}
open Trajectory.Body.Link


open LinearFlow Gauge

variable {R T K δ κ L ξ D U : ℝ}

open Trajectory (StripChain)
variable {γ : ℝ} {q : Plan γ} {e : Method q.setup}
  {F : ℝ → State → Fast} {M N H V : ℝ}

open Trajectory (Slot StripField activeStrip NearLip Ray direction)
local notation "Input" => ℝ × State × State


local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Modes4" => Grid 4 → (ℕ → Ω) → ℝ
variable {n : ℕ} {w : Input} {a b : ℝ} {C E : ℝ}


def TerminalTests (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (e : Method q.setup) (B R T K δ L ξ : ℝ) : Prop :=
  ∀ D > (0:ℝ), ∀ᶠ j in atTop,
    (∀ (g : Gauge W φ e B (scale j)) w y, Ends (γ/2) D j w y →
      g.ModeCosts R T w y K (scale j) δ L ξ) ∧
    (∀ (g' : Gauge W φ e.half B (scale (j+1))) w y, Ends (γ/2) D (j+1) w y →
      g'.ModeCosts R T w y K (scale j) δ L ξ)

def TerminalPairs (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method s.setup) (e : Method q.setup)
    (B J V R κ : ℝ) : Prop :=
  ∀ᶠ J' in atTop, ∀ᶠ j in atTop,
    (∀ g : Gauge W φ e B (scale j),
      SensorPairs W φ m B J V γ (scale j) g J' R (modePrice κ (scale j)/3)) ∧
    (∀ g' : Gauge W φ e.half B (scale (j+1)),
      SensorPairs W φ m B J V γ (scale j) g' J' R (modePrice κ (scale j)/3))

structure SampleTests (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method s.setup) (e : Method q.setup)
    (B J V c κ : ℝ) : Prop where
  moving : ∀ᶠ N in atTop, VisitSigned W φ m B J V γ N c κ
  range : ∃ D > (0:ℝ), ∀ᶠ N in atTop, CanonicalBand W φ m B J V γ N D
  pairs : ∀ᶠ R in atTop, TerminalPairs W φ m e B J V R κ
  terminal : ∃ᶠ R in atTop, ∃ᶠ T in atTop, FullWindow W φ e B R T →
    ∃ δ > 0, δ < 1 ∧ ∃ L > 0, ∃ ξ, 2*ξ+δ < 1/2 ∧
      ∃ᶠ K in atTop, TerminalTests W φ e B R T K δ L ξ

variable {c : ℝ}

theorem SampleTests.control (h : SampleTests W φ m e B J V c κ)
    (hb : d.s.β ≤ γ) (hk : 0 < κ)
    (hg : SensorWindows W φ e B)
    (hf : ∀ᶠ N in atTop, MassComparison W φ m B J V γ N U κ)
    (hv : ∀ᶠ N in atTop, VisitSigned W φ m B J V γ N c κ → VisitRates W φ m B J V γ N r κ) :
    StripControl W φ m e B J V r κ := by
  obtain ⟨D',hd,hr⟩ := h.range
  refine (h.terminal.and_eventually (hg.and h.pairs)).mono ?_
  rintro R ⟨hR,hh,hp⟩
  refine (hR.and_eventually hh).mono ?_
  rintro T ⟨hT,ht⟩ hw
  obtain ⟨δ,hδ,hu,L,hL,ξ,hξ,hh'⟩ := hT hw
  refine ⟨δ,hδ,hu,L,hL,ξ,hξ,hh'.mono ?_⟩
  intro K hK A A' ha ha' D hD
  obtain ⟨J',hs,hp'⟩ := ((ht A A' ha ha').and hp).exists
  refine ⟨D',hd,?_⟩
  filter_upwards [hK D hD,hs,hp',scale_tendsto.eventually hf,
    scale_tendsto.eventually h.moving,scale_tendsto.eventually hv,
    scale_tendsto.eventually hr,scale_tendsto.eventually (band_size hd hk)]
    with j h₁ h₂ h₃ h₄ h₆ h₇ h₈ h₉ g g'
  exact ⟨h₁.1 g,h₁.2 g',measurements_of_pairs h₄ h₉ hb h₈ (h₇ h₆)
    h₂.1 h₂.2 (h₃.1 g) (h₃.2 g')⟩

end Batch
end Critical.Shield.Method.Vary
