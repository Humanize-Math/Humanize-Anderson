import Critical.SpatialRestartOrbitTerminalClaims
import Critical.SpatialRestartOrbitTerminalCalibration
import Critical.SpatialRestartOrbitTerminalScale
import Critical.SpatialRestartOrbitTerminalReceipt
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance terminalDriverFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Shot TwoLoop.Return.Difference

theorem spin_driver (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (family : Alarm.Family m)
    (h₁ : OffBall.Clipping W φ 64 B)
    (h₂ : OffBall.Clipping W φ ((crudePrice m+2)+10) B)
    (h₃ : OffBall.Clipping W φ (crudePrice m+2) (B/2))
    (hsc : Screens W φ m 2 B (crudePrice m+13))
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hβ : β ≤ 1/100000000) (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ θ D₀ : ℝ, 0 < θ → θ ≤ 1/5000000000 → 1 ≤ D₀ →
    ∀ᶠ N in atTop, ∀ {A M σ : ℝ} {x : State} {s : Gauge W φ m B A}
      (d : Board s (-A,x,0) N θ M)
      (p : FlatBoard d.room.self_of_nhds θ D₀),
      (-A,x,0) ∈ Plate β J A → 0 < x.2.1 → x.2.1^2 * N ≤ 64 →
      Through (s.sample x) P (-β*A) (2*R) →
      ∀ {b : ℝ → State} {r v : ℝ} {L : Coordinates.Kinetic}, 0 < σ →
      cellMassSpeed A N J σ b r → ‖L‖ ≤ 1 → |σ⁻¹*v| ≤ 800/Real.sqrt N →
      let e := arcDirection b r v (σ • L)
      let X := readingVelocity (Tangent.Radii.radius A A θ 0) x.2.1 e
      ∀ i < p.grid.part.count,
        p.terminalRows.D i X ≤ N^(1/50:ℝ)*σ →
        p.SpinChecks i X x.2.1 (duoScale N σ) (256*(1+|D₀|)) →
        p.SpinPatterns i x.2.1 → e ≠ 0 → p.TurnRates i X (duoScale N σ) := by
  filter_upwards [spin_calibration W φ m hB family h₁ h₂ h₃ hsc hT hh hδ hβ hg] with R hr
  filter_upwards [hr,eventually_ge_atTop (0:ℝ)] with J hj hJ
  intro θ D₀ hθ hu hM
  have hc : 0 < 256*(1+|D₀|) := by positivity
  obtain ⟨A₀,hS⟩ := eventually_atTop.mp
    (hj.and ((Room.coord_small (W:=W) (B:=B) φ m).and
      ((annularGain_large 128).and ((annular_powers hθ hc).and
      ((FreeSum.eventual_clearance hθ hc).and
      (FlatBoard.spin_palette hθ hc))))))
  filter_upwards [eventually_ge_atTop A₀,eventually_ge_atTop (64:ℝ),
    eventually_ge_atTop Reading.report_bound.choose,eventually_ge_atTop (4*φ.radius),
    Tangent.Origin.grows.eventually (eventually_ge_atTop (64*(J+40))),
    FlatBoard.spin_margin] with N h₀ hN hb hφ h₂ hmarg
  intro A M σ x s d p hP hg hq hrun b r v L hσ hm hL hl e X i hi hD hs hp he
  obtain ⟨hden,hcost,hann,hpow,hclear,hpalette⟩ := hS A (h₀.trans d.fit.low)
  have hw : x.2.1 ≤ 1 := by
    nlinarith only [hq,hN,mul_le_mul_of_nonneg_right hN (sq_nonneg x.2.1)]
  have hq' : x.2.1^2*A ≤ 128 := by
    linarith only [hq,mul_le_mul_of_nonneg_left d.fit.high (sq_nonneg x.2.1)]
  have hd : x.2.1/4 ≤ |p.spinDen i| :=
    hden d.room.self_of_nhds d.room hP hq' hrun (s.flat_shot p.grid i) (p.terminal_before hi)
  obtain ⟨hsσ,_,_,ha⟩ := macro_velocity d.fit p.grid.fit hm hσ hL hl hJ h₂ hg hw
  obtain ⟨hsmall,hres⟩ := hmarg d.fit.low hσ.le hD
  have hR : 0 ≤ p.terminalRows.D i X + Board.reserve A (duoScale N σ)/2 := by
    have hu : 0 ≤ p.terminalRows.D i X := ENNReal.toReal_nonneg
    have hH := hσ.le.trans hsσ
    have ha := s.pos
    unfold Board.reserve
    positivity
  have heps : d.room.self_of_nhds.data.i.ε * φ.radius < 1 / 2 := by
    have hu : d.room.self_of_nhds.data.i.ε = Real.exp (-(-(-A))) :=
      record_scale d.room.self_of_nhds.pos x
    rw [hu,neg_neg,Real.exp_neg,inv_mul_lt_iff₀ (Real.exp_pos _)]
    linarith only [s.pos,hφ,Real.add_one_le_exp A,d.fit.low]
  have hA := (show 1 ≤ N by linarith only [hN]).trans d.fit.low
  intro hi' hl' hu'
  exact p.spin_rates hi' hl' hu' hθ.le hA (by linarith only [hpow.1]) hg hM
    (hclear hpow.2.2.2.2.1 (p.ready.cells ⟨i,hi⟩))
    (hpalette hpow.2.2.2.2.1 (p.ready.cells ⟨i,hi⟩)) hd hR hres (hb.trans d.fit.low)
    (hcost d.room.self_of_nhds heps _ _ (s.flat_shot p.grid i).bound) hann
    ((ha he).trans hsmall) hs hp

end Board
end Gauge
end Critical.Shield.Method.Vary
