import Critical.TangentTrialBlock
import Critical.AnnulusFreeTrialChain
import Critical.AnnulusFreeTrialBad
import Critical.AnnulusFreeTrialJumps
import Critical.TangentDuoCrudeRecursion

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance jointTrialReadingsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1350000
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


open Channel Local Lattice FreeSum Even Metric Shot Room
open Tangent.Radii
open Lifts (MatrixData)
local notation "Atom" => UnitTorus × UnitTorus
local notation "Column" => Tangent.Match.Velocity MatrixData
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {i : ℕ} {θ H D₀ κ δ : ℝ} {E : Set (ℕ → Ω)}


namespace Board

open Alarm.OffBall Alarm.Selection


/-- The expected readings of a time-dependent trial are bounded by the
norm of its full initial velocity, including its time coordinate. -/
theorem SensorSetup.trial_readings {u : ℝ} (g : SensorSetup W φ m B K u)
    (hB : 0 < B) (family : Alarm.Family m)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hgauge : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {θ : ℝ}, 0 < θ → ∀ M : ℝ,
    ∀ᶠ N in atTop, ∀ {A : ℝ} {w : Input} {s : Gauge W φ m B A}
      (d : Board s w N θ M),
      w ∈ Plate β J A → 0 < w.2.1.2.1 → ‖w.2.1.2.1‖ ≤ 1 →
      Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
      d.SafeCost → (∀ i, ∀ h : i ≤ Tangent.Radii.count N A θ, d.Calibrated h) →
      ∀ X : Column, ∀ i ≤ Tangent.Radii.count N A θ,
      d.physicalReadings.D i X ≤ readingLimit A*‖forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X‖ := by
  filter_upwards [g.trial_jumps hB family hT hh hδ hβ hgauge,
    Room.trial_chain g hB family hT hh hδ hβ hgauge] with R hj hc
  filter_upwards [hj,hc] with J hj hc
  obtain ⟨n,hc⟩ := hc
  intro θ hθ M
  have ht := Tangent.Radii.crude_ready q.beta hβ hθ
  have hε : 0 < β*θ/8 := div_pos (mul_pos q.beta hθ) (by norm_num)
  obtain ⟨T,ht'⟩ := eventually_atTop.mp (hc.and ((Room.crude_ready m B (n+2)).and
    (Room.width_moment (by decide : 0 < 128) W φ m hB)))
  filter_upwards [eventually_ge_atTop T,hj hθ hε M,
    Board.trial_bad W φ m B hh K,ht] with N hN hj hd ht
  intro A w s d hP hg hx hrun hs hc' X i hi
  let a := d.room.self_of_nhds
  let v := forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X
  have hL : A/2 ≤ -w.1 := (show A/2 ≤ A by linarith only [s.pos]).trans hP.1
  obtain ⟨hc,hm,hu⟩ := ht' A (hN.trans d.fit.low)
  refine d.fit.crude_triangle (D:=fun j => d.physicalReadings.D j X) ht (norm_nonneg v) ?_ hi
  intro j h
  let y := s.scheduled d.fit d.small h
  have hr := d.fit.pos h
  obtain ⟨E,hE,hE',he⟩ := hj d hP hg hx hrun hs hc' X j h
  obtain ⟨F,hF,hF',hf⟩ := hc d.room y (d.radius_upper h) hP hrun
  have hh := y.trial_estimate a hm d.room hx (hu a d.room hL) hE hF hf he (hd d hL hx X h hE' hF')
  rw [Real.exp_log hr] at hh
  exact (d.reading_charge j h X).trans_le hh

end Board
end Gauge
end Critical.Shield.Method.Vary
