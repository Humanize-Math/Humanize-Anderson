import Critical.AnnulusEvenLimit

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularEvenAbsorbFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 120000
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



def fund (v A H Y : ℝ) :=
  Real.exp (16*A) * (2*(Real.exp (3*A)*H) + Real.exp (-(v+54)*A)*(Y+Y))

theorem fund_nonneg {v Y : ℝ} (hh : 0 ≤ H) (hy : 0 ≤ Y) : 0 ≤ fund v A H Y := by
  unfold fund
  positivity

theorem fund_bound {v Y : ℝ} (ha : 1 ≤ A) (hh : 0 ≤ H) (hy : Real.exp ((v+50)*A)*H ≤ Y) :
    Real.exp ((v+29)*A) * fund v A H Y ≤ Y := by
  have hn := (mul_nonneg (Real.exp_pos _).le hh).trans hy
  have h₁ : 2 ≤ Real.exp A := by linarith only [ha,Real.add_one_le_exp A]
  have h₂ : 4 ≤ Real.exp (2*A) := by
    rw [two_mul,Real.exp_add]
    nlinarith only [h₁]
  unfold fund
  rw [←mul_assoc,mul_add]
  refine le_trans (b:=Y/2+Y/2) (add_le_add ?_ ?_) (by linarith only)
  · rw [le_div_iff₀ (by norm_num : (0:ℝ)<2)]
    refine le_trans (b:=(Real.exp ((v+29)*A)*Real.exp (16*A)*4*Real.exp (3*A))*H)
      (by exact le_of_eq (by ring)) (le_trans ?_ hy)
    refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h₂ (by positivity)) (by positivity)).trans_eq ?_) hh
    simp only [←Real.exp_add]
    ring_nf
  · rw [le_div_iff₀ (by norm_num : (0:ℝ)<2)]
    refine le_trans (b:=(Real.exp ((v+29)*A)*Real.exp (16*A)*4*Real.exp (-(v+54)*A))*Y)
      (by exact le_of_eq (by ring)) (mul_le_of_le_one_left hn ?_)
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ (by positivity))
      (by positivity)).trans ?_
    simp only [←Real.exp_add,Real.exp_le_one_iff]
    linarith only [ha]

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem penalty_bound (j : ℕ)
    (hr : Reading.report_bound.choose * (4/β^2) ≤ Real.exp A)
    (hu : (ν₀).real ((h₀).safe (level s N θ j))ᶜ ≤ Real.exp (-(crudePrice m + 2)*A)) :
    d.penalty j ≤ Real.exp (-(historyExponent m+54)*A) := by
  have hh : 108+2*historyExponent m ≤ crudePrice m := le_max_right _ _
  have hx : Real.sqrt ((ν₀).real ((h₀).safe (level s N θ j))ᶜ) ≤
      Real.exp (-(historyExponent m+55)*A) := by
    refine Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le,hu.trans ?_⟩
    rw [sq,←Real.exp_add,Real.exp_le_exp]
    nlinarith only [mul_le_mul_of_nonneg_right hh s.pos.le]
  have hc := Reading.report_bound.choose_spec.1
  refine (mul_le_mul hx hr (by positivity) (Real.exp_pos _).le).trans_eq ?_
  rw [←Real.exp_add]
  ring_nf

end Board
end Gauge
end Critical.Shield.Method.Vary

