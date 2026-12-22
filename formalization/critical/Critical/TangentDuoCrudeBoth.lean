import Critical.TangentDuoCrudeBlock
import Critical.AnnulusFreeCrudeLength
import Critical.AnnulusFreeCrudeBad
import Critical.AnnulusFreeCrudeJumps
import Critical.TangentDuoCrudeRecursion

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance jointCrudeBothInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Alarm.OffBall Alarm.Selection FlatBoard

/-- A common upper bound for the uncut readings, obtained by recursion
over the earlier windows. The direction is arbitrary on both grids. -/
theorem SensorSetup.crude_both {u : ℝ} (g : SensorSetup W φ m B K u)
    (hsc : Screens W φ m 2 B (crudePrice m+13)) (hB : 0 < B) (family : Alarm.Family m)
    (hnorm : Collar.normalized m) (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hgauge : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {θ : ℝ}, 0 < θ → ∀ M D₀ : ℝ,
    ∀ᶠ N in atTop, ∀ {A : ℝ} {x : State} {s : Gauge W φ m B A}
      (d : Board s (-A,x,0) N θ M) (b : FlatBoard d.room.self_of_nhds θ D₀),
      (-A,x,0) ∈ Plate β J A → 0 < x.2.1 → ‖x.2.1‖ ≤ 1 → 1 ≤ x.2.1*A →
      x.2.1^2 * N ≤ 64 →
      Through (s.sample x) P (-β*A) (2*R) → ∀ e : State,
      let X := readingVelocity (Tangent.Radii.radius N A θ 0) x.2.1 e
      let Y := readingVelocity (Tangent.Radii.radius A A θ 0) x.2.1 e
      (∀ i ≤ Tangent.Radii.count N A θ, d.physicalReadings.D i X ≤ readingLimit A*‖e‖) ∧
      (∀ i ≤ b.grid.part.count, b.terminalRows.D i Y ≤ readingLimit A*‖e‖) := by
  filter_upwards [g.crude_jumps hsc hB family hnorm hT hh hδ hβ hgauge,
    Room.jump_chain g hB family hT hh hδ hβ] with R hj hc
  filter_upwards [hj,hc] with J hj hc
  obtain ⟨n,hc⟩ := hc
  intro θ hθ M D₀
  have ht := Tangent.Radii.crude_ready q.beta hβ hθ
  have hε : 0 < β*θ/8 := div_pos (mul_pos q.beta hθ) (by norm_num)
  obtain ⟨T,ht'⟩ := eventually_atTop.mp (hc.and ((Room.crude_ready m B n).and
    (ht.and (FlatBoard.crude_bad W φ m B hh K))))
  filter_upwards [eventually_ge_atTop T,hj hθ hε M D₀,
    Board.crude_bad W φ m B hh K,ht] with N hN hj hd ht
  intro A x s d b hP hg hx hga hq hrun e X Y
  let a := d.room.self_of_nhds
  obtain ⟨hc,hm,hu,hb⟩ := ht' A (hN.trans d.fit.low)
  obtain ⟨h₁,h₂⟩ := hj d b hP hg hq hrun e
  constructor
  · have hf : forward (Tangent.Radii.radius N A θ 0) x.2.1 X = (0,e,0) :=
      Gauge.reading_forward (d.fit.pos (Nat.zero_le _)) hg e
    intro i hi
    refine d.fit.crude_triangle (D:=fun j => d.physicalReadings.D j X) ht (norm_nonneg e) ?_ hi
    intro j h
    let y := s.scheduled d.fit d.small h
    have hr := d.fit.pos h
    have hy : Real.log (Tangent.Radii.radius N A θ j) ≤ -β*A := (d.radius_upper h).trans
      (by linarith only [mul_le_mul_of_nonneg_right hβ s.pos.le,s.pos])
    obtain ⟨E,hE,hE',he⟩ := h₁ j h
    obtain ⟨F,hF,hF',hs⟩ := hc a y hy hP hrun
    have hh := y.crude_estimate a hm d.room hga hf hE hF hs he (hd d hg hx e h hE' hF')
    rw [Real.exp_log hr] at hh
    exact (d.reading_charge j h X).trans_le hh
  · have hf : forward (Tangent.Radii.radius A A θ 0) x.2.1 Y = (0,e,0) :=
      Gauge.reading_forward (b.grid.fit.pos (Nat.zero_le _)) hg e
    intro i hi
    refine b.grid.crude_triangle (D:=fun j => b.terminalRows.D j Y) hu (norm_nonneg e) ?_ hi
    intro j h
    let y := s.flat_shot b.grid j
    obtain ⟨E,hE,hE',he⟩ := h₂ j h
    obtain ⟨F,hF,hF',hs⟩ := hc a y (b.grid.interval j).2 hP hrun
    exact y.crude_estimate a hm d.room hga hf hE hF hs he (hb b hg hx e j hE' hF')

end Board
end Gauge
end Critical.Shield.Method.Vary
