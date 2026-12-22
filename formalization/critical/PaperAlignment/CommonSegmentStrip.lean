import PaperAlignment.CommonSegmentEnding
import PaperAlignment.SecantRestored
import PaperAlignment.SecantBand
import PaperAlignment.SecantRaw

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonSegmentStripFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem strip_terminal_data (v : Gauge W φ m B L) (p z : State) (y : ℝ)
    (c : ℝ → ℝ) (k i : ℕ) :
    v.stoppedSample y p z c k i (v.grid.firstFace y+1) =
        v.chartStage (v.grid.firstFace y) ∘ secantPath p z c k i ∧
      v.stopTime y (v.grid.firstFace y+1) = radiusTime y := by
  rw [stoppedSample,stopIndex,min_eq_right (Nat.le_succ _),stopTime,if_neg (Nat.not_succ_le_self _)]
  exact ⟨rfl,rfl⟩

theorem grid_segment_of_chart {j : ℕ} (h : Meter.SegmentSafe (v.chartStage j x) t a m₀ V) :
    Meter.SegmentSafe (v.gridPhase j x) t a m₀ V := by
  rw [v.gridPhase_chart]
  intro u hu
  have hn := h u hu
  exact ⟨hn.positive,hn.small,hn.amount,fun x => hn.gap (restore W x)⟩

theorem StripBands.of_terminal
    (hn : 0 < N) (hz : 0 < Z) (hD : Meter.shellConstant ≤ D₀)
    (h : Meter.SegmentBandBounds μ₀ (S.d S.n) (S.t S.n) a m₀ (S.P S.n)
      N (N^ξ) (N^(2*ξ)*(Z/N))) :
    Nonempty (StripBands μ₀ S a m₀ Z N D₀ ξ) := by
  refine ⟨⟨_,_,mul_le_mul_of_nonneg_right hD (Real.rpow_nonneg hn.le _),?_,h⟩⟩
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD (Real.rpow_nonneg hn.le _))
    (div_pos hz hn).le

theorem ZeroMassTrack.terminal_grid (h : v.ZeroMassTrack J R T p z c)
    (w : v.ChordStrip J R A T)
    (hx : Trajectory.Body.Safe β J L p) (hz : Trajectory.Body.Safe β J L z)
    (hs : 1/Real.sqrt L ≤ β/1024) (hi : i < k) (ho : v.Observation y)
    (hm : ‖m₀‖ ≤ β/1024) {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
    let a := chordAnchor p z k i
    let j := v.grid.firstFace y
    let f := secantPath p z c k i
    let t := radiusTime y
    (∃ M J₀ C : ℝ, Meter.Regular (v.chartStage j ∘ f) t a M J₀ C) ∧
      Meter.SegmentSafe ((v.chartStage j ∘ f) u) t a m₀ (t/(β/2)) ∧
      Meter.SegmentSafe ((v.gridPhase j ∘ f) u) t a m₀ (t/(β/2)) := by
  intro a j f t
  have ha := (chord_node (Chord.safe_ends hx hz v.pos) hi).trans (w.region.range.small.trans hs)
  obtain ⟨M,I,E,h₁⟩ := h.stopped_regular w hx hz hs hi ho ha (v.grid.firstFace y+1)
  have h₂ := h.strip_segment w hx hz hs hi ho hm hu (v.grid.firstFace y+1)
  obtain ⟨he,ht⟩ := v.strip_terminal_data p z y c k i
  simp only [stripTable,he,ht] at h₁ h₂
  exact ⟨⟨M,I,E,h₁⟩,h₂,grid_segment_of_chart h₂⟩

#print axioms ZeroMassTrack.terminal_grid
end Gauge
end Critical.Shield.Method.Vary
