import Critical.AnnulusBallState

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularBallResidualFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 190000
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
variable [StandardBorelSpace Ω] [Nonempty Ω]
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


open scoped ENNReal



local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus


variable {k : ℕ}


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)



open Shot.Backheat Room

variable {i l n f o : ℕ} {η b ε D κ c : ℝ}
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => s.grid.t (l+1)
local notation "window" => f+2+2*(4*n)
local notation "raise" => ((window)+2)*(6*n+7)
local notation "E₀" => Real.exp (c*A)*H

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem sandwich_loss (ha : s.Account (Real.exp (2*A))) (hi : i < s.grid.k) :
    4/β^2/s.grid.t (i+1) ≤ Real.exp (10*A) := by
  have hh : 4/β^2 ≤ Real.exp (2*A)^2 := by
    refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (one_div_nonneg.mpr (half_pos q.beta).le)
      ha.gap 2)
    field_simp [q.beta.ne']
    ring
  have ht := (one_div_le_one_div_of_le s.startTime_pos (s.grid.first (i+1) hi)).trans ha.start
  rw [←mul_one_div]
  refine (mul_le_mul hh ht (one_div_nonneg.mpr (s.grid.pos _).le) (sq_nonneg _)).trans_eq ?_
  rw [←pow_add,←Real.exp_nat_mul]
  push_cast
  ring_nf

theorem paused_operator (ha : s.Account (Real.exp (2*A))) (hk : k ≤ endIndex)
    (hi : i < s.grid.k) (z : ℕ → Ω) :
    (σ₀)*‖d.earlyOperator hk X hi z‖ ≤ Real.exp (10*A)*
      (Real.exp (11*A)*‖X.2.2.2‖ + (σ₀)*‖d.beforeFace hk X i z i‖) := by
  let a := (h₀).faceContact hi
  have he : a.S = s.grid.t (i+1) := (h₀).face_time hi
  have hu : a.S ≤ 1 := he.trans_le (s.grid.unit _ hi)
  have hc : 0 < (σ₀) := Shot.factor_pos A (r₀) w.2.1.2.1 X
  have hb : kineticCost s ≤ Real.exp (11*A) := by
    refine (le_add_of_nonneg_right (Real.exp_pos (10*A)).le).trans ?_
    simpa only [show (10:ℝ)+1=11 by norm_num] using bill_price ha (le_refl 10)
  have hv := Reading.sandwich_budget a z hu
    ((h₀).bounded hi.le (restore W z)) (v₀).2.1 (d.beforeFace hk X i z i)
  rw [he] at hv
  refine (mul_le_mul_of_nonneg_left hv hc.le).trans ?_
  rw [mul_left_comm,mul_add,mul_left_comm (σ₀),slope_matrix]
  have hh := kineticCost_nn s
  exact mul_le_mul (sandwich_loss ha hi)
    (add_le_add (mul_le_mul_of_nonneg_right hb (norm_nonneg _)) le_rfl)
    (add_nonneg (mul_nonneg hh (norm_nonneg _)) (mul_nonneg hc.le (norm_nonneg _)))
    (Real.exp_pos _).le

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem modest_count (m : Method q.setup) :
    ∀ᶠ A in atTop, ∀ (s : Gauge W φ m B A), ((s.grid.k:ℝ)+1)*2 ≤ Real.exp (2*A) := by
  filter_upwards [eventually_ge_atTop (2*q.setup.loss.K+2)] with A ha s
  rw [two_mul,Real.exp_add]
  have hp := Real.add_one_le_exp A
  have hh := q.setup.loss.pos
  exact le_trans (b:=(2*q.setup.loss.K+2)*(A+1))
    (by linarith only [s.grid.count,hh,s.pos])
    (mul_le_mul (by linarith only [ha,hp]) hp (by linarith only [s.pos]) (Real.exp_pos _).le)


theorem state_price_factor {A V Z : ℝ} (ha : 256 ≤ A) (hv : 0 ≤ V) (hz : 0 ≤ Z) :
    Real.exp (10*A)*(Real.exp (11*A)*V + Z)+2*Z ≤ Real.exp (22*A)*(V+Z) := by
  have hh : Real.exp (10*A)+2 ≤ Real.exp (22*A) := by
    have hu : 1 ≤ Real.exp (10*A) := Real.one_le_exp_iff.mpr (by linarith only [ha])
    have he : 3 ≤ Real.exp (12*A) := by linarith only [Real.add_one_le_exp (12*A),ha]
    rw [show 22*A=10*A+12*A by ring,Real.exp_add]
    nlinarith only [he,hu]
  rw [mul_add,mul_add,←mul_assoc,←Real.exp_add,add_assoc,← add_mul _ _ Z]
  exact add_le_add (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (by linarith only [ha])) hv) (mul_le_mul_of_nonneg_right hh hz)

theorem state_add_factor {A V c H : ℝ} (ha : 256 ≤ A) (hv : V ≤ Real.exp (2*A))
    (hh : 0 ≤ H) : Real.exp (c*A)*H + V*(Real.exp (c*A)*H) ≤ Real.exp ((c+3)*A)*H := by
  have he : 1+V ≤ Real.exp (3*A) := by
    rw [show 3*A=2*A+A by ring,Real.exp_add]
    have h₁ : 1 ≤ Real.exp (2*A) := Real.one_le_exp_iff.mpr (by linarith only [ha])
    have h₂ : 2 ≤ Real.exp A := by linarith only [ha,Real.add_one_le_exp A]
    nlinarith only [h₁,h₂,hv]
  rw [←one_add_mul,←mul_assoc,add_comm c,add_mul 3,Real.exp_add]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le) hh

end Board
end Gauge
end Critical.Shield.Method.Vary

