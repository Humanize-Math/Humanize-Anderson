import Critical.TangentFlowSpaceJump
import Critical.TangentFlowSpacePairRoute

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentFlowSpacePairBudgetFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000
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


open Trajectory (direction)
namespace Board
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}


local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => Mesh.firstFace (Gauge.grid s) (rtime i))
local notation "history" => Room.records (h₀) (r₀)

open Cubic.Warm



def pulseCost (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :=
  (Room.jump_waves W φ m B).choose

theorem pulse_missed (hs : d.SafeCost) (hj : j < endIndex)
    {l : ℕ} (hl : l < indices (j+1)) (hβ : 8/β^2 ≤ Real.exp A)
    (hh : 0 ≤ H) :
    Real.sqrt ((ν₀).real ((h₀).safe (l+1))ᶜ)*
        (8/β^2*(Real.exp ((historyExponent m+50)*A)*H)) ≤ Real.exp (-(A/400))*H := by
  have he := (measureReal_mono (μ:=(ν₀))
    (compl_subset_compl.mpr (Shot.later_safe (h₀) (show l+1 ≤ indices (j+1) from hl)))).trans
      (hs (j+1) hj)
  have hc : 108+2*historyExponent m ≤ crudePrice m := le_max_right _ _
  have h₁ : Real.sqrt ((ν₀).real ((h₀).safe (l+1))ᶜ) ≤
      Real.exp (-((historyExponent m+55)*A)) := by
    refine Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le,he.trans ?_⟩
    rw [sq,← Real.exp_add,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hc s.pos.le]
  refine (mul_le_mul h₁ (mul_le_mul_of_nonneg_right hβ (by positivity)) (by positivity)
    (Real.exp_pos _).le).trans ?_
  rw [← mul_assoc,← mul_assoc,← Real.exp_add,← Real.exp_add]
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (by linarith only [s.pos])) hh

theorem pulse_activation_small (q : Plan β) (W : WhiteNoiseLaw
    (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∀ᶠ N in atTop, ∀ {A θ : ℝ} {w : Input} {s : Gauge W φ m B A},
    ∀ (_ : Fit N A θ) (_ : s.Room w) {H : ℝ}, 0 ≤ H →
      q.setup.M * quarterPrice A *
        (6*impulsePrice A H*pulseCost W φ m B + impulsePrice A H*(pulseCost W φ m B)^2) +
          Real.exp (-(A/400))*H ≤
          grading N * (Cubic.allowanceScale N*w.2.1.2.1*H)/8000514 := by
  let c := pulseCost W φ m B
  let D := 8000514*(1+q.setup.M*9*(6*c+c^2))
  have he := (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero.eventually
    (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2400))
  obtain ⟨N₀,h'⟩ := eventually_atTop.1 he
  filter_upwards [eventually_ge_atTop (40:ℝ),eventually_ge_atTop (800*D),
    eventually_ge_atTop N₀] with N hn hd hl A θ w s f h H hh
  have hu := h' A (hl.trans f.low)
  rw [Real.rpow_one] at hu
  have hx : D ≤ Real.exp (A/800) := by
    linarith only [hd,hn,f.low,Real.add_one_le_exp (A/800)]
  have hs : 0 < A := s.pos
  have hz : Real.exp (A/800)*Real.exp (-(A/400))*A^3 ≤ 1 := by
    conv_lhs => rhs;rw [← Real.exp_log hs]
    rw [← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add,Real.exp_le_one_iff]
    push_cast
    linarith only [(div_le_iff₀ hs).mp hu]
  have hb : D * Real.exp (-(A/400)) ≤ grading N*(Cubic.allowanceScale N*w.2.1.2.1) := by
    refine le_of_mul_le_mul_left ?_ (pow_pos hs 3)
    rw [mul_comm (A^3)]
    exact ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le)
      (by positivity : 0 ≤ A^3)).trans hz).trans (column_activation_weight f h hn)
  have hl' := mul_le_mul_of_nonneg_right hb hh
  have ht : Real.exp (-(A/200))*Real.exp (A/400) = Real.exp (-(A/400)) := by
    rw [← Real.exp_add];ring_nf
  unfold D c at hl'
  rw [← ht] at hl' ⊢
  unfold quarterPrice impulsePrice
  linarith only [hl']

end Board
end Gauge
end Critical.Shield.Method.Vary
