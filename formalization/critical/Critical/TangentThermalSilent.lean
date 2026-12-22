import Critical.TangentThermalPanel
import Critical.TangentThermalBudget
import Critical.TangentFlowSpacePairSpeed

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance thermalSilentInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 700000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge


namespace Room
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "I" => Grid 4
variable (h : s.Room w)
open Outer.Modulation
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2

local notation "ν₁" => Seed.product P

open RealAxis.HeatSymbol Outer Outer.Residual
open Alarm.OffBall.Collar

open Alarm.OffBall

open Alarm.OffBall.Source

local notation "τ₀" => s.grid.logPoint (j+1)

variable {h} {γ : ℝ} {hj : j < s.grid.k}
local notation "p₀" => h.contact hj.le (s.grid.arc_right j)
local notation "p₁" => h.contact hj (s.grid.arc_left (j+1))

theorem MarkedPanel.potential (p : h.MarkedPanel hj γ) (hr : Board.ReadySwitch s)
    {x : UnitTorus} {z : ℕ → Ω} (hx : h.Quiet (j+1) 0 x z) :
    ‖((p₁).b.V z-(p₀).b.V z) ((p₀).G z (Shot.markedSource (p₀) x))‖ ≤
      2*Real.exp A^14*Real.exp (-(γ*A^2)) := by
  obtain ⟨u,hu,he⟩ := p.tail z x
  let D := (p₁).b.V z-(p₀).b.V z
  have hh : D (u:H) = 0 := by
    have hu' := quiet_insert s j (h.mask j z) hu
      (hx j (Nat.lt_succ_self _) (by simp))
    rw [show D = (h.stage (j+1)).V (restore W z)-(h.stage j).V (restore W z) from rfl,
      ← h.potential,← h.potential,h.evolve,add_sub_cancel_left,hu']
  have hd : ‖D‖ ≤ Real.exp A^7+Real.exp A^7 :=
    (norm_sub_le _ _).trans (add_le_add
      ((hr.2.2 h hj (s.grid.arc_left (j+1))).bare z)
      ((hr.2.2 h hj.le (s.grid.arc_right j)).bare z))
  have hg := D.le_of_opNorm_le hd ((p₀).G z (Shot.markedSource (p₀) x) - (u:H))
  rw [map_sub,hh,sub_zero] at hg
  exact hg.trans ((mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by ring))

variable (U V : (ℕ → Ω) → Op) (c : ℝ) (v : Input)

theorem MarkedPanel.rate (p : h.MarkedPanel hj γ)
    {x : UnitTorus} {z : ℕ → Ω} (hx : h.Quiet (j+1) 0 x z)
    (hj' : h.correctedJet V c (j+1) v z - h.correctedJet U c j v z =
      s.update j (h.pulse U c j v z)) :
    let M := h.correctedJet V c (j+1) v z
    let L := h.correctedJet U c j v z
    ‖(M-L) ((p₀).G z (Shot.markedSource (p₀) x))‖ ≤
      (‖M‖+‖L‖)*(Real.exp A^7*Real.exp (-(γ*A^2))) := by
  intro M L
  obtain ⟨u,hu,he⟩ := p.tail z x
  have hh : (M-L) (u:H) = 0 := by
    rw [show M-L = _ from hj']
    exact h.quiet_rate j z v (h.correctedJet U c j v z) hu
      (hx j (Nat.lt_succ_self _) (by simp))
  have hg := (M-L).le_of_opNorm_le (norm_sub_le M L)
    ((p₀).G z (Shot.markedSource (p₀) x) - (u:H))
  rw [map_sub,hh,sub_zero] at hg
  exact hg.trans (mul_le_mul_of_nonneg_left he (by positivity))

open Tangent.Cubic.Warm

theorem MarkedPanel.jump (p : h.MarkedPanel hj γ) (hr : Board.ReadySwitch s)
    (hb : 1/β ≤ Real.exp A) (x : Ends)
    {z : ℕ → Ω} (hx : h.Quiet (j+1) 0 x.1 z) (hy : h.Quiet (j+1) 0 x.2 z)
    (hz : z ∈ h.safe (j+1))
    (hj' : h.correctedJet V c (j+1) v z - h.correctedJet U c j v z =
      s.update j (h.pulse U c j v z)) :
    let X := h.adjustedForm U c hj.le (s.grid.arc_right j) v
    let Y := h.adjustedForm V c hj (s.grid.arc_left (j+1)) v
    ‖(Y (Tangent.Cubic.Warm.sample x)).tangent z - (X (Tangent.Cubic.Warm.sample x)).tangent z‖ ≤
      100*Real.exp A^36*Real.exp (-(γ*A^2))*
        (‖Trajectory.Body.kinetic v.2.1‖ + (‖h.correctedJet V c (j+1) v z‖+‖h.correctedJet U c j v z‖)) := by
  intro X Y
  have hz' := Shot.later_safe h (Nat.le_succ j) hz
  have ht := hr.2.2 h hj (s.grid.arc_left (j+1))
  have hu : ‖(p₁).G z‖ ≤ Real.exp A :=
    ((p₁).solve z).choose_spec.2.trans ((div_le_div_of_nonneg_right
      (h.observation_time hj (s.grid.arc_left (j+1))) q.beta.le).trans hb)
  have he : (p₁).S⁻¹ ≤ Real.exp A^6 := by
    change (time (-(τ₀)))⁻¹ ≤ _
    rw [time,neg_neg]
    exact ht.start
  unfold X Y adjustedForm
  rw [Shot.adjusted_read _ _ _ _ _ _ _ _ _ hz,Shot.adjusted_read _ _ _ _ _ _ _ _ _ hz']
  exact Shot.marked_pair (p₀) (p₁) z rfl rfl v.2.1
    (h.correctedJet U c j v z) (h.correctedJet V c (j+1) v z)
    (Shot.markedSource (p₀) x.1) (Shot.markedSource (p₀) x.2)
    (by linarith only [ht.large]) (Real.exp_pos _).le hu (ht.bare z) he
    (p.bounded z x.1) (p.size x.2) (p.potential hr hx) (p.potential hr hy)
    (p.rate U V c v hy hj')

end Room
end Gauge
end Critical.Shield.Method.Vary

