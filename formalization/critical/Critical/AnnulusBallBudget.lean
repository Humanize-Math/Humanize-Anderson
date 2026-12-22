import Critical.AnnulusBallLift

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularBallBudgetFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem short_budget {A H B T U S M R : ℝ} {a b o : ℕ} (hA : 2 ≤ A) (hH : 0 ≤ H)
    (ht : 0 < T) (hu : 0 < U) (hs : 0 ≤ S) (hm : 0 ≤ M) (hr : 0 ≤ R)
    (ht' : T ≤ A^o * U) (hb' : B ≤ A) (hs' : S ≤ A^b) (hm' : M ≤ A^a*H)
    (hr' : R ≤ Real.exp (A/25600)*H/U) :
    B*T*(S*M*(A^5/U)+R) ≤ A^(o+b+a+7)*(Real.exp (A/25600)*H) := by
  have ha : 1 ≤ A := by linarith
  have ha' : 0 < A := zero_lt_one.trans_le ha
  have hp := Real.one_le_exp_iff.mpr (by positivity : 0 ≤ A/25600)
  let Y := Real.exp (A/25600)*H
  have hY : H ≤ Y := le_mul_of_one_le_left hH hp
  have hY' := hH.trans hY
  let V := A^(b+a+5)*(Y/U)
  have h₁ : R ≤ V := hr'.trans (le_mul_of_one_le_left
    (div_nonneg hY' hu.le) (one_le_pow₀ ha))
  have h₂ : S*M*(A^5/U) ≤ V := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul hs' (hm'.trans
      (mul_le_mul_of_nonneg_left hY (by positivity))) hm (by positivity))
      (show 0 ≤ A^5/U by positivity)).trans_eq ?_
    unfold V
    rw [pow_add,pow_add]
    ring
  have hv : S*M*(A^5/U)+R ≤ A*V := by
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hA (hr.trans h₁)]
  refine (mul_le_mul (mul_le_mul hb' ht' ht.le ha'.le) hv
    (add_nonneg (by positivity) hr) (by positivity)).trans_eq ?_
  unfold V Y
  rw [show o+b+a+7 = (o+(b+a+5))+2 by omega,pow_add,pow_add]
  field_simp
  ring

end Board
end Gauge
end Critical.Shield.Method.Vary

