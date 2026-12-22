import PAM4D.HeatOrigin
import Critical.LoopFall
import Critical.LoopMass

/-! Average over the physical mollifier before integration in
time. The comparison remains uniform at arbitrarily small times. -/
noncomputable section
namespace Critical.TwoLoop.Return
open Filter MeasureTheory Set
open scoped Topology
set_option maxHeartbeats 57000
variable {T U K D : ℝ} {f g : ℝ → ℝ}
open PAM4D FixedMass
local notation "X" => Coordinates 4
variable (m : UnitTorusMollifier) {t : ℝ}

variable {L : ℝ}

def torusWeight (m : UnitTorusMollifier) (L t : ℝ) :=
  ∫ x, m.φ x * massive L t x

theorem torus_measurable (L : ℝ) : Measurable (torusWeight m L) := by
  have hh := (m.smooth.continuous.measurable.comp
    (measurable_snd (α := ℝ))).mul (massive_meas L)
  exact (hh.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

def defect (m : UnitTorusMollifier) (L t : ℝ) (x : X) :=
  m.φ x * massive L t x - m.φ x * euclidean t x

theorem defect_est (hL : 0 < L) (hx : m.radius ≤ L/2) (ht : 0 < t)
    (hu : t ≤ L^2) (x : X) :
    |defect m L t x| ≤ m.φ x * ((imageCost+1)/L^2) := by
  by_cases hh : m.radius < ‖x‖
  · simp [defect,m.support x hh]
  rw [defect,← mul_sub,abs_mul,abs_of_nonneg (m.nonneg x)]
  exact mul_le_mul_of_nonneg_left (massive_sub hL ((not_lt.mp hh).trans hx) ht hu) (m.nonneg x)

private theorem massive_at (L t : ℝ) : Measurable (massive L t) :=
  measurable_const.mul (measurable_const.mul (periodHeat4Real_measurable L t))

private theorem defect_meas (L t : ℝ) : Measurable (defect m L t) := by
  have hm := m.smooth.continuous.measurable
  have he : Measurable (euclidean t) := by unfold euclidean squareSum;fun_prop
  exact (hm.mul (massive_at L t)).sub (hm.mul he)

theorem defect_int (hL : 0 < L) (hx : m.radius ≤ L/2) (ht : 0 < t)
    (hu : t ≤ L^2) : Integrable (defect m L t) := by
  apply ((density_int m).mul_const ((imageCost+1)/L^2)).mono'
    (defect_meas m L t).aestronglyMeasurable
  exact Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (defect_est m hL hx ht hu x)

theorem torus_integrand (hL : 0 < L) (hx : m.radius ≤ L/2) (ht : 0 < t)
    (hu : t ≤ L^2) : Integrable (fun x => m.φ x * massive L t x) := by
  apply ((defect_int m hL hx ht hu).add (integrable_weight m ht)).congr
  exact Eventually.of_forall fun x => sub_add_cancel _ _

theorem torus_error (hL : 0 < L) (hx : m.radius ≤ L/2) (ht : 0 < t)
    (hu : t ≤ L^2) : |torusWeight m L t - weight m t| ≤ (imageCost+1)/L^2 := by
  rw [torusWeight,weight,← integral_sub (torus_integrand m hL hx ht hu) (integrable_weight m ht)]
  change |∫ x, defect m L t x| ≤ _
  refine abs_integral_le_integral_abs.trans ((integral_mono (defect_int m hL hx ht hu).abs
    ((density_int m).mul_const _) (defect_est m hL hx ht hu)).trans_eq ?_)
  rw [integral_mul_const,m.mass,one_mul]

end Critical.TwoLoop.Return
