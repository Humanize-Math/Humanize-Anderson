import Critical.TangentDuoSpinSheetRemote
import Critical.TangentDuoSpinSheetIdle
import Critical.TangentDuoSpinSheetLive
import Critical.AnnulusFreeGapFinish

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spinSheetCompleteInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 950000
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

open Cubic.Warm Even
open Alarm.OffBall Alarm.Selection

namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "Column" => Tangent.Match.Velocity MatrixData
local notation "r₀" => Tangent.Radii.radius A A θ 0

open Cubic.Feed (duoScale)
open Tangent.Match
open FlatBoard Room
local notation "PT" => UnitTorus × UnitTorus

open TwoLoop.Return.Difference

theorem SensorSetup.sheet_complete {u : ℝ} (g : SensorSetup W φ m B K u)
    (hcover : RestartCover W φ m B K)
    (hsc : Screens W φ m 2 B (crudePrice m+13))
    (hB : 0 < B) (family : Alarm.Family m)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hgauge : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) (hd : DecisionJets W φ m B)
    (hpat : Room.TerminalPatterns W φ m B K) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ θ : ℝ, 0 < θ → θ ≤ 1 →
    ∀ᶠ D₀ in atTop, ∀ᶠ N in atTop, ∀ {A M H : ℝ} {x : State} {s : Gauge W φ m B A}
      (d : Board s (-A,x,0) N θ M)
      (p : FlatBoard d.room.self_of_nhds θ D₀),
      D₀ ≤ A → (-A,x,0) ∈ Plate β J A → 1 ≤ x.2.1*A → x.2.1^2 * N ≤ 64 →
      Through (s.sample x) P (-β*A) (2*R) →
      ∀ {X : Column} {i}, ∀ hi : i < p.grid.part.count,
        p.SheetFrame hi X x.2.1 H → 0 < H →
        (forward (Tangent.Radii.radius A A θ 0) x.2.1 X ≠ 0 →
          p.SpinAxis hi X H ∧ p.SpinNear hi X H ∧ p.SpinPrecise hi X H) →
        p.SheetTests hi X H := by
  filter_upwards [g.sheet_remote hcover hsc hB family hT hh hδ hβ hgauge hd hpat] with R ht
  filter_upwards [ht] with J ht
  intro θ hθ hu
  obtain ⟨T,hT'⟩ := eventually_atTop.1 (FlatBoard.gap_test W φ m B hd hθ hu)
  filter_upwards [ht θ hθ hu] with D₀ ht
  filter_upwards [ht,eventually_ge_atTop T] with N ht hn
  intro A M H x s d p hD hP hga hq hrun X i hi f hH hne
  have hall : p.SpinAxis hi X H ∧ p.SpinNear hi X H ∧ p.SpinPrecise hi X H := by
    by_cases hz : forward (Tangent.Radii.radius A A θ 0) x.2.1 X = 0
    · exact p.sheet_idle hi hz hH.le
    exact hne hz
  obtain ⟨ha,hnear,hprecise⟩ := hall
  obtain ⟨hroot,hstep⟩ := ht d p hD hP hga hq hrun hi f ha
  exact ⟨hnear,hprecise,hT' A (hn.trans d.fit.low) d p hi hP (by change A ≤ - -A; simp)
    hH f ha,hroot,hstep⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
