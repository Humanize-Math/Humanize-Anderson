import Critical.AnnulusFreeTerminalStep
import Critical.AnnulusFreeTerminalCenter
import Critical.TangentDuoSpinSheetFrame
import Critical.TangentDuoSpinWhole

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance remoteSheetBudgetInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem SensorSetup.sheet_remote {u : ℝ} (g : SensorSetup W φ m B K u)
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
        p.SheetFrame hi X x.2.1 H → p.SpinAxis hi X H →
        p.SpinRemoteRoot hi X H ∧ p.SpinRemoteStep hi X H := by
  filter_upwards [spin_patterns_ready hcover hB family hT hh hδ hβ hd hpat,
    spin_calibration W φ m hB family g.base g.full g.half hsc hT hh hδ hβ hgauge] with R ht hc
  filter_upwards [ht,hc] with J ht hc
  intro θ hθ hu
  filter_upwards [ht θ hθ hu] with D₀ ht
  have hc' : 0 < 256*(1+|D₀|) := by positivity
  obtain ⟨T,hT'⟩ := eventually_atTop.mp (hc.and ((annularGain_large 128).and
    ((annular_powers hθ hc').and
      ((FreeSum.eventual_clearance hθ hc').and (FlatBoard.spin_palette hθ hc')))))
  filter_upwards [ht,eventually_ge_atTop T,eventually_ge_atTop Reading.report_bound.choose,
    eventually_ge_atTop FreeSum.normal256,eventually_ge_atTop Turn.stop] with N ht hn hb hσ hτ
  intro A M H x s d p hD hP hga hq hrun X i hi f axis
  obtain ⟨hden,hgain,hpow,hclear,hpalette⟩ := hT' A (hn.trans d.fit.low)
  have hq' : x.2.1^2*A ≤ 128 := by
    linarith only [hq,mul_le_mul_of_nonneg_left d.fit.high (sq_nonneg x.2.1)]
  have hde : x.2.1/4 ≤ |p.spinDen i| :=
    hden d.room.self_of_nhds d.room hP hq' hrun (s.flat_shot p.grid i) (p.terminal_before hi)
  have h₁ : 64 ≤ A := by linarith only [f.large]
  have htm : A ≤ (historyExponent m+62)*A := by
    exact le_mul_of_one_le_left s.pos.le (by linarith only [historyExponent_nonneg m])
  refine ⟨p.spin_remote_root hi f.budget h₁ f.nonneg f.sharp f.excluded htm
    (spin_sheet_cost h₁ f.growth (spin_small_cell f.shortage f.tiny) f.nonneg f.report
      (historyExponent m)) axis family.moving,?_⟩
  letI := p.turn_pos hi
  exact p.spin_remote_step hi f.budget f.shortage h₁ f.log f.cutoff hD hθ.le f.coupling hga
    (hclear hpow.2.2.2.2.1 (p.ready.cells ⟨i,hi⟩))
    (hpalette hpow.2.2.2.2.1 (p.ready.cells ⟨i,hi⟩)) hde
    (hb.trans d.fit.low) hgain (hσ.trans d.fit.low) (hτ.trans d.fit.low)
    f.nonneg f.depth (fun h => (le_abs_self _).trans (f.normalized h)) f.supply
    (ht d p hP f.coupling hrun i hi)

end Board
end Gauge
end Critical.Shield.Method.Vary
