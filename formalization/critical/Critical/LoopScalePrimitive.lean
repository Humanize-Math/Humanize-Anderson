import Critical.LoopOscillation

/-! The leading quadratic term has zero net logarithmic variation.
On a finite interval, only its values at the two heat endpoints remain. -/
noncomputable section
namespace Critical.TwoLoop.Return.Difference
open Filter MeasureTheory Set FixedMass PAM4D Modes
open scoped Topology ComplexConjugate
set_option maxHeartbeats 320000
local notation "I" => Grid 4
local notation "X" => Coordinates 4
variable {t τ η ε L ℓ C N T : ℝ} {Q : KineticMatrix} {k d : I}

variable (m : UnitTorusMollifier)
def normal := (4*Real.pi)^2
def spatialMain (t : ℝ) (d : I) (x : X) :=
  phase d x^2 * euclidean t x / (normal*t)
def primitive (m : UnitTorusMollifier) (d : I) (t : ℝ) :=
  2/normal * ∫ x, m.φ x * (phase d x^2 * euclidean t x)
def mainVelocity (m : UnitTorusMollifier) (d : I) (t : ℝ) :=
  ∫ x, velocity m x * spatialMain t d x

theorem normal_lower : 1 ≤ normal := by
  unfold normal
  nlinarith only [Real.two_le_pi]

theorem normal_pos : 0 < normal := zero_lt_one.trans_le normal_lower

theorem main_cont (t : ℝ) (d : I) : Continuous (spatialMain t d) := by
  have hh := phase_cont d
  unfold spatialMain euclidean squareSum
  fun_prop

theorem derivative (ht : 0 < t) (d : I) :
    HasDerivAt (primitive m d) (mainVelocity m d t) t := by
  have hd := variation m (main_cont t d)
  simp only [smul_eq_mul] at hd
  let u (r : ℝ) := (Real.log r-Real.log t)/2
  have hu : HasDerivAt u (t⁻¹/2) t := ((Real.hasDerivAt_log ht.ne').sub_const _).div_const _
  have hz : u t = 0 := by simp [u]
  have hv := ((hd.comp_of_eq t hu hz.symm).const_mul (2*t))
  rw [show ∀ x : ℝ, 2*t*(x*(t⁻¹/2)) = x from fun x => by field_simp;ring] at hv
  refine hv.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds ht] with r hr
  have hr' : Real.exp (-u r) ^ 2 = t / r := by
    rw [sq,← Real.exp_add,show -u r+-u r = Real.log t - Real.log r by unfold u;ring,
      Real.exp_sub,Real.exp_log ht,Real.exp_log hr]
  simp only [primitive,Function.comp_apply,spatialMain,euclidean,phase_smul,squareSum_smul,mul_pow,hr']
  rw [← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [show -(t/r * squareSum x) / (4*t) = -squareSum x / (4*r) by field_simp;ring]
  field_simp [normal_pos.ne']
  ring

def span (m : UnitTorusMollifier) := 4096*m.radius^2

theorem span_nonneg : 0 ≤ span m := by unfold span;positivity

theorem phase_bound (hd : Short d) {x : X} (hx : ‖x‖ ≤ m.radius) :
    phase d x^2 ≤ span m := by
  refine (phase_sq hd x).trans ?_
  unfold span
  linarith only [square_bound m x hx]

theorem primitive_bound (ht : 0 < t) (hd : Short d) :
    |primitive m d t| ≤ (2/normal *span m)*weight m t := by
  have hp := normal_pos
  have hn (x : X) : 0 ≤ m.φ x * (phase d x^2*euclidean t x) :=
    mul_nonneg (m.nonneg _) (mul_nonneg (sq_nonneg _) (by unfold euclidean;positivity))
  rw [primitive,abs_mul,abs_of_pos (by positivity : 0 < 2/normal),
    abs_of_nonneg (integral_nonneg hn),mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [weight,← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall hn) ((integrable_weight m ht).const_mul _) ?_
  filter_upwards with x
  by_cases hx : m.radius < ‖x‖
  · simp [m.support x hx]
  rw [mul_left_comm (span m)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (phase_bound m hd (le_of_not_gt hx)) (by unfold euclidean;positivity)) (m.nonneg x)

end Critical.TwoLoop.Return.Difference
