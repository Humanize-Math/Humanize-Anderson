import Critical.TangentFlowSpaceCovered

/-! Transport through an annulus in the physical Fourier coordinates. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentFlowSpaceJumpRateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


/-- Exponential room for the sampled derivative of a single insertion. -/
def quarterPrice (A : ℝ) := 9 * Real.exp (-(A/200))
def impulsePrice (A H : ℝ) := Real.exp (A/400)*H

theorem quarter_nonneg (A : ℝ) : 0 ≤ quarterPrice A := by unfold quarterPrice; positivity

theorem quarter_large (A : ℝ) :
    9^4*Real.exp (-(1/50)*A) ≤ quarterPrice A ^ 4 := by
  apply le_of_eq
  rw [quarterPrice,mul_pow,← Real.exp_nat_mul]
  push_cast
  ring_nf

theorem column_activation_weight (f : Fit N A θ) (h : s.Room w)
    (ht : 40 ≤ N) : 1 ≤ A^3*(grading N*(Cubic.allowanceScale N*w.2.1.2.1)) := by
  have hh := h.inside.strength.1
  have hg := pos_of_mul_pos_left (Real.pi_pos.trans_le hh) (Real.sqrt_nonneg _)
  have he : Real.sqrt (-w.1) ≤ A :=
    Real.sqrt_le_iff.mpr ⟨le_of_lt s.pos,by nlinarith only [h.hi,ht,f.low]⟩
  have hs : 1 ≤ A*w.2.1.2.1 :=
    (le_trans (by linarith only [Real.one_le_pi_div_two] : 1 ≤ Real.pi) hh).trans
      ((mul_le_mul_of_nonneg_left he hg.le).trans_eq (mul_comm _ _))
  have hn := zero_lt_one.trans f.positive
  have ha : 1 ≤ Cubic.allowanceScale N :=
    Real.one_le_rpow f.positive.le (by norm_num)
  have hp : (N^2)*(A*w.2.1.2.1) ≤ A^2*(A*w.2.1.2.1) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn.le f.low 2) (zero_le_one.trans hs)
  rw [grading,show A^3*((N^2)⁻¹*(Cubic.allowanceScale N*w.2.1.2.1)) =
    A^2*(A*w.2.1.2.1)*Cubic.allowanceScale N/N^2 by ring,le_div_iff₀ (by positivity)]
  rw [one_mul]
  have he₀ := mul_le_mul_of_nonneg_left hs (sq_nonneg N)
  rw [mul_one] at he₀
  exact (he₀.trans hp).trans (le_mul_of_one_le_right
    (mul_nonneg (sq_nonneg _) (zero_le_one.trans hs)) ha)

theorem column_activation_small (q : Plan β) (W : WhiteNoiseLaw
    (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∀ᶠ N in atTop, ∀ {A θ : ℝ} {w : Input} {s : Gauge W φ m B A},
    ∀ (_ : Fit N A θ) (_ : s.Room w) {H : ℝ}, 0 ≤ H →
      q.setup.M * quarterPrice A *
        (6*impulsePrice A H*columnCost W φ m B + impulsePrice A H*(columnCost W φ m B)^2) ≤
          grading N * (Cubic.allowanceScale N*w.2.1.2.1*H)/8000514 := by
  let c := columnCost W φ m B
  let D := 8000514*q.setup.M*9*(6*c+c^2)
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
  rw [← ht] at hl'
  unfold quarterPrice impulsePrice
  linarith only [hl']

end Board
end Gauge
end Critical.Shield.Method.Vary
