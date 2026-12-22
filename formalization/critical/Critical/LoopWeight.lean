import FixedMass.DistributionLaw
import PAM4D.Heat

/-! The averaged four-dimensional return density. At small times
the bounded density absorbs the singularity. At large times the
radius of its support controls the error in replacing it by a point. -/
noncomputable section
namespace Critical.TwoLoop.Return
open Filter MeasureTheory Set
open scoped Topology
set_option maxHeartbeats 410000
variable {T U K D : ℝ} {f g : ℝ → ℝ}
open PAM4D FixedMass
local notation "X" => Coordinates 4
variable (m : UnitTorusMollifier) {t : ℝ}

theorem density_int : Integrable m.φ := by
  by_contra h
  exact one_ne_zero (m.mass.symm.trans (integral_undef h))

theorem density_bound : 0 ≤ m.bound := (abs_nonneg _).trans (m.bounded 0)

def weight (m : UnitTorusMollifier) (t : ℝ) :=
  ∫ x, m.φ x * (Real.exp (-squareSum x / (4*t))/t)

theorem weight_measurable : Measurable (weight m) := by
  have hh : Measurable (fun z : ℝ × X =>
      m.φ z.2 * (Real.exp (-squareSum z.2 / (4*z.1))/z.1)) := by
    have hm := m.smooth.continuous.measurable
    unfold squareSum
    fun_prop
  exact (hh.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

theorem exp_bound (ht : 0 < t) (x : X) :
    Real.exp (-squareSum x / (4*t)) ≤ 1 :=
  Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (squareSum_nonneg x)) (by positivity))

theorem integrable_weight (ht : 0 < t) :
    Integrable (fun x => m.φ x * (Real.exp (-squareSum x / (4*t))/t)) := by
  have hm := m.smooth.continuous.measurable
  refine ((density_int m).mul_const (1/t)).mono' (by apply Measurable.aestronglyMeasurable;unfold squareSum;fun_prop) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (m.nonneg _) (by positivity))]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (exp_bound ht x) ht.le) (m.nonneg x)

theorem weight_nonneg (ht : 0 < t) : 0 ≤ weight m t :=
  integral_nonneg fun x => mul_nonneg (m.nonneg x) (by positivity)

theorem weight_upper (ht : 0 < t) : weight m t ≤ m.bound * (4*Real.pi)^2 * t := by
  let c := m.bound * (4*Real.pi)^2 * t
  have hi := (euclideanHeat4_integrable ht).const_mul c
  calc
    _ ≤ ∫ x, c * euclideanHeat4 t x := by
      apply integral_mono (integrable_weight m ht) hi
      intro x
      change m.φ x * _ ≤ c * euclideanHeat4 t x
      refine (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (m.bounded x))
        (by positivity : 0 ≤ Real.exp (-squareSum x / (4*t))/t)).trans_eq ?_
      unfold euclideanHeat4 c
      field_simp [Real.pi_ne_zero]
      ring
    _ = _ := by rw [integral_const_mul,euclideanHeat4_integral ht,mul_one]

end Critical.TwoLoop.Return
