import Critical.TangentDuoSpinAccept
import Critical.TangentDuoSpinWhole
import Critical.TangentDuoTurnOrders

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoSpinJointFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem SensorSetup.spin_joint {u : ℝ} (g : SensorSetup W φ m B K u)
    (hcover : RestartCover W φ m B K)
    (hsc : Screens W φ m 2 B (crudePrice m+13))
    (hB : 0 < B) (family : Alarm.Family m)
    (hnorm : Collar.normalized m) (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) (hd : DecisionJets W φ m B)
    (hpat : Room.TerminalPatterns W φ m B K) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ θ : ℝ, 0 < θ → θ ≤ 1/5000000000 →
    ∀ᶠ D₀ in atTop, ∀ᶠ N in atTop, ∀ {A M σ : ℝ} {x : State} {s : Gauge W φ m B A}
      (d : Board s (-A,x,0) N θ M)
      (p : FlatBoard d.room.self_of_nhds θ D₀),
      (-A,x,0) ∈ Plate β J A → 0<x.2.1 → x.2.1^2 * N ≤ 64 →
      Through (s.sample x) P (-β*A) (2*R) →
      ∀ {b : ℝ → State} {r v : ℝ} {L : Coordinates.Kinetic}, 0 < σ →
      cellMassSpeed A N J σ b r → ‖L‖ ≤ 1 → |σ⁻¹*v| ≤ 800/Real.sqrt N →
      let e := arcDirection b r v (σ • L)
      let X := readingVelocity (Tangent.Radii.radius A A θ 0) x.2.1 e
      ∀ i, ∀ hi : i < p.grid.part.count,
        p.terminalRows.D i X ≤ N^(1/50:ℝ)*σ →
        p.SpinProjected hi X x.2.1 (duoScale N σ) → p.SpinReceipt hi X (duoScale N σ) →
        p.SpinChecks i X x.2.1 (duoScale N σ) (256*(1+|D₀|)) ∧ p.SpinPatterns i x.2.1 := by
  have hc' : 0 ≤ crudePrice m := (by linarith only [abs_nonneg m.badRate] :
    0 ≤ |m.badRate|+12).trans (crudePrice_ge m)
  have ht := tendsto_id.const_mul_atTop (show (0:ℝ) < 2 by norm_num)
  filter_upwards [spin_patterns_ready hcover hB family hT hh hδ hβ hd hpat,
    ht.eventually (terminal_safe hc' family hh hB hδ hβ hT g.half hsc),
    spin_calibration W φ m hB family g.base g.full g.half hsc hT hh hδ hβ hg]
    with R hp hs hc
  filter_upwards [hp,ht.eventually hs,hc,eventually_ge_atTop (0:ℝ)] with J hp hs hc hJ
  intro θ hθ hθ'
  filter_upwards [hp θ hθ (by linarith only [hθ'])] with D₀ hp
  obtain ⟨T,hT'⟩ := eventually_atTop.1 (hs.and (hc.and
    ((terminal_size W φ m B hnorm (by linarith only [hh])).and
       (spin_accept W φ m B (D₀:=D₀) hθ (by linarith only [hθ'])))))
  filter_upwards [hp,eventually_ge_atTop T,eventually_ge_atTop (64:ℝ),
    Tangent.Origin.grows.eventually (eventually_ge_atTop (64*(J+40)))] with N hp hn hN h₂
  intro A M σ x s d p hP hg hq hrun b r v L hσ hm hL hl e X i hi hD hproj hrec
  obtain ⟨hs,hcal,hsize,hacc⟩ := hT' A (hn.trans d.fit.low)
  have hw : x.2.1 ≤ 1 := by
    nlinarith only [hq,hN,mul_le_mul_of_nonneg_right hN (sq_nonneg x.2.1)]
  have hs₀ : ‖x.2.1‖ ≤ 1 := by rwa [Real.norm_eq_abs,abs_of_pos hg]
  have hs' : Trajectory.Body.Safe β (2*J) A x := by
    have hu : Trajectory.Body.Safe β (2*J) (- -A) x := hP.2.2
    rwa [neg_neg] at hu
  have hq' : x.2.1^2*A ≤ 128 := by
    linarith only [hq,mul_le_mul_of_nonneg_left d.fit.high (sq_nonneg x.2.1)]
  obtain ⟨ha,hv,_,hf⟩ := macro_velocity d.fit p.grid.fit hm hσ hL hl hJ h₂ hg hw
  have hH := hσ.le.trans ha
  have hh' : x.2.1/4 ≤ |p.spinDen i| :=
    hcal d.room.self_of_nhds d.room hP hq' hrun (s.flat_shot p.grid i) (p.terminal_before hi)
  refine ⟨hacc p hi hH hg (d.origin_lower hP)
    (hD.trans (turn_scale_price d.fit.positive.le hσ.le)) hh' ?_ ?_ hproj hrec,
    hp d p hP hg hrun i hi⟩
  · by_cases he : e = 0
    · refine p.spin_quiet_size ?_ hH i
      rw [show forward (Tangent.Radii.radius A A θ 0) x.2.1 X = (0,e,0) from
        Gauge.reading_forward (p.grid.fit.pos (Nat.zero_le _)) hg e,he]
      rfl
    exact hsize p hH hs₀ (X:=X)
      (hv.trans (mul_le_mul_of_nonneg_left ha (Real.exp_pos _).le)) ((hf he).trans ha) i
  · refine hs d.room.self_of_nhds hs' hrun _ ?_
    have hb := p.terminal_levels hi.le
    change s.grid.firstFace (p.grid.atTime i) ≤ s.grid.firstFace (p.grid.atTime p.grid.part.count) at hb
    rwa [p.grid.last] at hb

end Board
end Gauge
end Critical.Shield.Method.Vary
