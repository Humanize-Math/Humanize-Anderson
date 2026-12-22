import Critical.AnnulusPointDiagonal


noncomputable section
namespace Critical.Tangent.Reading
open PAM4D FixedMass MeasureTheory Modes Lifts Match TwoLoop.Physical TwoLoop.Return.Difference
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance annularPointPriceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000

local notation "I" => Grid 4
variable {G : KineticMatrix} {t R : ℝ} {f : I → ℝ}


local notation "Op" => UnitTorusOperator
variable {T : Op}


theorem released_estimate (hG : matrixCube G (1/8)) (ht : 0 < t) (hu : t ≤ 1) (T : Op) :
    Fourth.Estimate (released G t T) (Fourth.size (released G t T)) := by
  let f := released G t T
  have hh : Fourth.Estimate f (9*‖T‖+|f 0|+4*‖project f‖) := by
    refine ⟨by positivity,?_⟩
    intro k
    have hm : 1 ≤ 1+frequency k := le_add_of_nonneg_right (squareSum_nonneg _)
    have hm' := one_le_pow₀ (n := 2) hm
    rw [Fourth.remainder,add_mul,add_mul]
    refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add
      (released_bound hG ht hu T k) (le_mul_of_one_le_right (abs_nonneg _) hm'))) ?_)
    exact (bowl_bound (project f) k).trans (mul_le_mul_of_nonneg_left
      (by rw [sq];exact le_mul_of_one_le_left (zero_le_one.trans hm) hm) (by positivity))
  exact hh.sharp

theorem projected_bound (hG : matrixCube G (1/8)) (ht : 0 < t) (hu : t ≤ 1)
    (he : f = released G t T) :
    ‖projected T‖ ≤ 32/t*(|t*f 0|+‖project f‖+Fourth.limit t f) := by
  subst f
  refine projected_norm T (mul_nonneg (by positivity)
    (add_nonneg (by positivity) (Fourth.limit_nonnegative ht.le _))) ?_
  intro k
  rw [← cancel hG ht T k]
  exact dressed_price hG ht hu (released_estimate hG ht hu T) k

open Trajectory.FirstContact

def report (ht : 0 < t) (T : Op) (x : UnitTorus × UnitTorus) :=
  ((t^3:ℝ):ℂ) * physicalHeatSmoothedKernel (show 0 < t/16 by positivity) T x

theorem report_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {t : ℝ} (ht : 0 < t), t ≤ 1 →
      ∀ (T : Op) x, ‖report ht T x‖ ≤ C*t*‖T‖ := by
  obtain ⟨H,hH,hh⟩ := exists_physicalHeatVector_norm_le_inverse
  refine ⟨256*H^2,by positivity,?_⟩
  intro t ht hu T x
  have hp : 0 < t/16 := by positivity
  have hv : t/16 ≤ 1 := by linarith only [hu]
  rw [report,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity : 0 ≤ t^3),
    physicalHeatSmoothedKernel]
  refine (mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans (mul_le_mul
    (hh hp hv x.1) ((T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hh hp hv x.2)
      (norm_nonneg _))) (norm_nonneg _) (by positivity))) (by positivity : 0 ≤ t^3)).trans_eq ?_
  field_simp
  ring

def charge := 4 * (Reading.report_bound.choose * 32)

theorem charge_nn : 0 ≤ charge :=
  mul_nonneg (by norm_num) (mul_nonneg Reading.report_bound.choose_spec.1 (by norm_num))

theorem charge_bound (hG : matrixCube G (1/8)) (ht : 0 < t) (hu : t ≤ 1)
    (he : f = released G t T) (x : UnitTorus × UnitTorus) :
    ‖report ht (projected T) x‖ ≤ charge*(|t*f 0|+‖project f‖+Fourth.limit t f) := by
  obtain ⟨hc,hh⟩ := report_bound.choose_spec
  rw [charge,mul_assoc (4:ℝ)]
  refine le_trans ?_ (le_mul_of_one_le_left (mul_nonneg (mul_nonneg hc
    (by norm_num : (0:ℝ) ≤ 32)) (add_nonneg (by positivity)
      (Fourth.limit_nonnegative ht.le _))) (by norm_num : (1:ℝ) ≤ 4))
  refine (hh ht hu _ x).trans ((mul_le_mul_of_nonneg_left
    (projected_bound hG ht hu he) (mul_nonneg hc ht.le)).trans_eq ?_)
  field_simp
  ring

end Critical.Tangent.Reading


