import PaperAlignment.SecantLine
import PaperAlignment.CommonSegmentTape

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance secantRestoredFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))

theorem grid_regular_of_chart {j : ℕ} {f : ℝ → State} {M I : ℝ}
    (h : Meter.Regular (v.chartStage j ∘ f) t m₀ M I C) :
    Meter.Regular (v.gridPhase j ∘ f) t m₀ M I C := by
  refine ⟨?_,h.nonneg,h.rate,?_,?_⟩
  · intro u hu s hs
    rw [Function.comp_apply,v.gridPhase_chart]
    have hn := h.safe u hu s hs
    exact ⟨hn.positive,hn.small,hn.amount,fun x => hn.gap (restore W x)⟩
  · intro u hu x
    rw [Function.comp_apply,v.gridPhase_chart]
    exact h.bound u hu (restore W x)
  intro u hu r hr
  rw [Function.comp_apply,Function.comp_apply,v.gridPhase_chart,v.gridPhase_chart]
  obtain ⟨hf,hg⟩ := h.compare u hu r hr
  exact ⟨fun x => hf (restore W x),hg⟩

theorem ZeroMassTrack.secant_regular (h : v.ZeroMassTrack J R T p z c)
    (w : v.ChordStrip J R A T)
    (hx : Trajectory.Body.Safe β J L p) (hz : Trajectory.Body.Safe β J L z)
    (hs : 1/Real.sqrt L ≤ β/1024) (hi : i < k)
    (hl : l₁ ≤ v.grid.k) (ht : v.grid.t l₁ ≤ t)
    (ht' : t ≤ (1+10*q.setup.δ/2)*v.grid.t l₁) (ha : ‖m₀‖ ≤ β/1024) :
    ∃ M J₀ C : ℝ,
      Meter.Regular (v.chartStage l₁ ∘ secantPath p z c k i) t m₀ M J₀ C ∧
      Meter.Regular (v.gridPhase l₁ ∘ secantPath p z c k i) t m₀ M J₀ C := by
  obtain ⟨_,_,_,hr⟩ := h.strip_regular w hx hz hs hi hl ht ht' ha
  exact ⟨_,_,_,hr,grid_regular_of_chart hr⟩

theorem ZeroMassTrack.grid_frame (h : v.ZeroMassTrack J R T p z c)
    (hs : 1/Real.sqrt L ≤ β/1024) (hi : i < k) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (j : ℕ) :
    Meter.Frame (v.gridPhase j (secantPath p z c k i u)) (arcMatrix p z k i u) := by
  have hx := (h.2 _ (segment_mem hi hu)).2.1
  rw [v.gridPhase_chart]
  exact (v.room_end hx.toInside (hx.small.trans hs)).strip_frame _


end Gauge
end Critical.Shield.Method.Vary
