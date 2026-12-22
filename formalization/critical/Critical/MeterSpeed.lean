import Critical.MeterTrial

/-! The sign and size of the physical velocities after solving
the twelve scalar equations, including the mass coordinate. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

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
open Trajectory (Rules velocities direction)
open Trajectory.Chart (moveCost)
open Lifts (MatrixData)
variable {C b : ℝ} {r : Rules}

namespace Pivot
variable (a : Pivot C N) (ρ : State)

theorem coordinates (he : a.hit ρ) : |ρ.1| + |ρ.2.1| + ‖ρ.2.2‖ ≤ 1 := by
  have hh := (a.chain ρ).all_coordinates (a.end_at ρ he)
  rw [Tangent.expense,abs_norm] at hh
  have hm := (a.chain ρ).input
  exact hh.trans ((mul_le_mul_of_nonneg_right (a.p.budget a.ready).absorb hm).trans
    ((one_mul _).le.trans a.input_le))

theorem scalar_velocity (he : a.hit ρ) :
    |(a.move ρ).1| ≤ Real.exp (8*N) := by
  have hn := a.ready.large
  have hh : |ρ.1| ≤ 1 := by linarith only [a.coordinates ρ he,abs_nonneg ρ.2.1,norm_nonneg ρ.2.2]
  have hs := sq_pos_of_pos (a.p.radius 0 (Nat.zero_le _))
  have hl : Real.exp N + 1 ≤ Real.exp (2*N) := by
    have hc : 2 ≤ Real.exp N := by linarith only [hn,Real.add_one_le_exp N]
    rw [two_mul,Real.exp_add]
    linarith only [hc,mul_le_mul_of_nonneg_right hc (Real.exp_pos N).le]
  change |-(a.shift + ρ.1/a.p.s 0^2)| ≤ _
  rw [abs_neg]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div,abs_of_pos hs]
  apply le_of_mul_le_mul_right _ hs
  rw [add_mul,div_mul_cancel₀ _ hs.ne']
  refine ((add_le_add a.scalar hh).trans hl).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.exp_pos _).le a.start 2) (Real.exp_pos _).le)
  rw [sq,← Real.exp_add,← Real.exp_add]
  congr 1
  ring

theorem coupling_velocity (he : a.hit ρ) : |(a.move ρ).2.1| ≤ C + 1 := by
  have hh : |ρ.2.1| ≤ 1 := by linarith only [a.coordinates ρ he,abs_nonneg ρ.1,norm_nonneg ρ.2.2]
  have hg := a.p.coupling
  have hc := a.ready.constant
  have ht := a.p.weak.trans (Real.rpow_le_one_of_one_le_of_nonpos a.ready.large (by norm_num))
  have hh' : a.p.g^2 ≤ a.p.g := by
    rw [sq]
    exact mul_le_of_le_one_right hg.le ht
  have hw : (a.p.g^2)^2 ≤ a.p.g := by
    rw [sq (a.p.g^2)]
    exact (mul_le_of_le_one_right (sq_nonneg _) (hh'.trans ht)).trans hh'
  have hl : |a.slope+a.d*(a.p.g^2)^2| ≤ C*a.p.g :=
    a.drift.trans ((mul_le_of_le_one_right (by positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos a.ready.large (by norm_num))).trans
      (mul_le_mul_of_nonneg_left hw hc))
  have hu : |a.d*(a.p.g^2)^2| ≤ C*a.p.g := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg (a.p.g^2))]
    exact mul_le_mul a.main hw (sq_nonneg _) hc
  change |-(a.slope + a.p.g*ρ.2.1)/(2*a.p.g)| ≤ _
  rw [abs_div,abs_neg,abs_of_pos (mul_pos zero_lt_two hg),div_le_iff₀ (by positivity)]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_pos hg]
  have hi := abs_sub (a.slope+a.d*(a.p.g^2)^2) (a.d*(a.p.g^2)^2)
  rw [add_sub_cancel_right] at hi
  linarith only [hi,hl,hu,mul_le_mul_of_nonneg_left hh hg.le,hg]

theorem speed_bound (he : a.hit ρ) (hc : C ≤ N) (ha : N ≤ A) :
    ‖direction (a.move ρ)‖ ≤ Real.exp (8*A) := by
  have hn := a.ready.large
  have h₁ : 1 ≤ Real.exp (8*A) := by linarith only [hn,ha,Real.add_one_le_exp (8*A)]
  have h₂ : ‖-(ρ.2.2)‖ ≤ 1 := by
    rw [norm_neg]
    linarith only [a.coordinates ρ he,abs_nonneg ρ.1,abs_nonneg ρ.2.1]
  rw [direction,Prod.norm_def,Prod.norm_def,norm_one,norm_zero,move,Prod.norm_def,Prod.norm_def,
    Real.norm_eq_abs,Real.norm_eq_abs]
  exact max_le h₁ (max_le (max_le ((a.scalar_velocity ρ he).trans
    (Real.exp_le_exp.mpr (by linarith only [ha]))) (max_le
    ((a.coupling_velocity ρ he).trans (by linarith only [Real.add_one_le_exp (8*A),hc,hn,ha]))
    (h₂.trans h₁))) (Real.exp_pos _).le)

end Pivot
end Critical.Shield.Method.Vary
