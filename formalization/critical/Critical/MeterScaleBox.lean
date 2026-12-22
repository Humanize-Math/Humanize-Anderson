import Critical.MeterDilation

/-! Scale-cost estimates on a dyadic window. The dilation reduces both
bounds to the single fixed interval [1/2,1]. -/
noncomputable section
namespace Critical.Shield.RollingNoise.Box
open PAM4D FixedMass MeasureTheory Set Topology Filter
open scoped FixedMass NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 420000

variable (φ : UnitTorusMollifier) {a R : ℝ}


structure Fits (R : ℝ) (u : Range a) : Prop where
  lower : R/2 ≤ (u:ℝ)
  upper : (u:ℝ) ≤ R

variable {u v : Range a} (hr : 0 < R)

def shrink (hr : 0 < R) (hu : Fits R u) : Range (1/2) :=
  ⟨(u:ℝ)/R, (le_div_iff₀ hr).mpr (by linarith only [hu.lower]),
    (div_le_one hr).mpr hu.upper⟩

private theorem scale (hu : Fits R u) (x : Coordinates 4) :
    realMollifierDilation4 u φ.φ x = R⁻¹^4 *
      realMollifierDilation4 (shrink hr hu) φ.φ (R⁻¹ • x) := by
  change _ = R⁻¹^4 * realMollifierDilation4 ((u:ℝ)/R) φ.φ (R⁻¹ • x)
  rw [realMollifierDilation4,realMollifierDilation4,div_pow,inv_div,inv_div,smul_smul,
    show R/(u:ℝ)*R⁻¹ = (u:ℝ)⁻¹ by rw [div_eq_mul_inv,mul_right_comm,mul_inv_cancel₀ hr.ne',one_mul]]
  rw [← mul_assoc,div_eq_mul_inv,← mul_assoc,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ hr.ne'),one_mul]

private theorem scaled_dist (hu : Fits R u) (hv : Fits R v) :
    dist (shrink hr hu) (shrink hr hv) = R⁻¹ * dist u v := by
  change dist ((u:ℝ)/R) ((v:ℝ)/R) = R⁻¹ * dist (u:ℝ) (v:ℝ)
  rw [Real.dist_eq,Real.dist_eq,← sub_div,abs_div,abs_of_pos hr,div_eq_inv_mul]

theorem single : ∃ K : ℝ, 0 ≤ K ∧ ∀ {a R : ℝ} {u v : Range a}, 0 < R → R ≤ 1 →
    Fits R u → Fits R v → ∀ x : Coordinates 4,
      ‖realMollifierDilation4 u φ.φ x - realMollifierDilation4 v φ.φ x‖ ≤
        K*R⁻¹^6*dist u v := by
  obtain ⟨K,hK,h⟩ := function_scale φ (show (0:ℝ) < 1/2 by norm_num)
  refine ⟨K,hK,?_⟩
  intro a R u v hr hr' hu hv x
  rw [scale φ hr hu,scale φ hr hv,← mul_sub,norm_mul,Real.norm_of_nonneg (by positivity)]
  have he := h (shrink hr hu) (shrink hr hv) (R⁻¹ • x)
  rw [scaled_dist hr hu hv] at he
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ R⁻¹^4)).trans ?_
  have hi := one_le_inv₀ hr |>.mpr hr'
  exact (le_mul_of_one_le_right (by positivity) hi).trans_eq (by ring)

theorem double : ∃ K : ℝ, 0 ≤ K ∧ ∀ {a R : ℝ} {u v : Range a}, 0 < R →
    Fits R u → Fits R v → ∀ x y : Coordinates 4,
    let f := fun z => realMollifierDilation4 u φ.φ z - realMollifierDilation4 v φ.φ z
    dist (f x) (f y) ≤ K*R⁻¹^6*dist u v * dist x y := by
  obtain ⟨K,hK,h⟩ := mixed_dilation φ (show (0:ℝ) < 1/2 by norm_num)
  refine ⟨K,hK,?_⟩
  intro a R u v hr hu hv x y
  have he := h (shrink hr hu) (shrink hr hv) (R⁻¹ • x) (R⁻¹ • y)
  dsimp only at he ⊢
  simp only [scale φ hr hu,scale φ hr hv,← mul_sub]
  rw [scaled_dist hr hu hv,dist_smul₀,Real.norm_of_nonneg (by positivity)] at he
  rw [dist_eq_norm,← mul_sub,norm_mul,Real.norm_of_nonneg (by positivity),← dist_eq_norm]
  exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ R⁻¹^4)).trans_eq (by ring)

end Critical.Shield.RollingNoise.Box
