import Critical.MeterDilationRate

/-! Extend divided differences of the dilated mollifier continuously across
the diagonal by integrating the scale derivative along the segment. -/
noncomputable section
namespace Critical.Shield.RollingNoise.Six
open PAM4D FixedMass MeasureTheory Set Topology Filter
open scoped FixedMass NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 420000

variable (φ : UnitTorusMollifier) {a : ℝ} (ha : 0 < a)


def slide (u v : Range a) (r : ℝ) : ℝ := v + r*((u:ℝ)-v)

def slope (u v : Range a) (z : Coordinates 4) :=
  ∫ r in (0:ℝ)..1, velocity φ (slide u v r,z)

private theorem slide_mem (u v : Range a) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    slide u v r ∈ Icc a 1 := by
  have he : slide u v r = r • (u:ℝ)+(1-r) • (v:ℝ) := by
    simp only [slide,smul_eq_mul]; ring
  rw [he]
  exact (convex_Icc a 1) u.property v.property hr.1 (sub_nonneg.mpr hr.2) (by ring)

private theorem slide_gap (u v u' v' : Range a) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    dist (slide u v r) (slide u' v' r) ≤ dist u u' + dist v v' := by
  rw [Real.dist_eq,show slide u v r-slide u' v' r =
    r * ((u:ℝ)-u') + (1-r) * ((v:ℝ)-v') by unfold slide; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hr.1,abs_of_nonneg (sub_nonneg.mpr hr.2)]
  exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) hr.2)
    (mul_le_of_le_one_left (abs_nonneg _) (by linarith only [hr.1]))

include ha

private theorem cont (u v : Range a) (z : Coordinates 4) :
    ContinuousOn (fun r => velocity φ (slide u v r,z)) (uIcc (0:ℝ) 1) := by
  rw [uIcc_of_le zero_le_one]
  intro r hr
  have hd : Continuous (fun x => (slide u v x,z)) := by unfold slide; fun_prop
  exact ((velocity_at φ (p := (slide u v r,z)) (ha.trans_le (slide_mem u v hr).1)).comp
    (f := fun x => (slide u v x,z)) hd.continuousAt).continuousWithinAt

theorem slope_eq (u v : Range a) (z : Coordinates 4) :
    ((u:ℝ)-v)*slope φ u v z =
      realMollifierDilation4 u φ.φ z - realMollifierDilation4 v φ.φ z := by
  let f (r) := realMollifierDilation4 (slide u v r) φ.φ z
  have h (r : ℝ) (hr : r ∈ uIcc (0:ℝ) 1) :
      HasDerivAt f (((u:ℝ)-v)*velocity φ (slide u v r,z)) r := by
    rw [uIcc_of_le zero_le_one] at hr
    have hu : HasDerivAt (slide u v) ((u:ℝ)-v) r := by
      simpa only [one_mul] using
        (((hasDerivAt_id' r).mul_const ((u:ℝ)-v)).const_add (v:ℝ))
    rw [mul_comm]
    exact (derivative_at φ (ha.trans_le (slide_mem u v hr).1) z).comp r hu
  rw [slope,← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt h
      ((continuousOn_const.mul (cont φ ha u v z)).intervalIntegrable)]
  simp [f,slide]

theorem slope_zero (u v : Range a) (z : Coordinates 4) (hz : φ.radius < ‖z‖) :
    slope φ u v z = 0 := by
  have he : EqOn (fun r => velocity φ (slide u v r,z)) (fun _ => 0) (uIcc (0:ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    intro r hr
    exact velocity_zero φ (ha.trans_le (slide_mem u v hr).1)
      ((mul_le_of_le_one_left φ.radius_nonneg (slide_mem u v hr).2).trans_lt hz)
  rw [slope,intervalIntegral.integral_congr he]
  simp

theorem slope_lip :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (u v u' v' : Range a) (x y : Coordinates 4),
      dist (slope φ u v x) (slope φ u' v' y) ≤ K * (dist u u' + dist v v' + dist x y) := by
  obtain ⟨K,hK,h⟩ := velocity_lip φ ha
  refine ⟨K,hK,fun u v u' v' x y => ?_⟩
  rw [dist_eq_norm,slope,slope,← intervalIntegral.integral_sub
    (cont φ ha u v x).intervalIntegrable (cont φ ha u' v' y).intervalIntegrable]
  have hb (r : ℝ) (hr : r ∈ uIoc (0:ℝ) 1) :
      ‖velocity φ (slide u v r,x) - velocity φ (slide u' v' r,y)‖ ≤
        K * (dist u u' + dist v v' + dist x y) := by
    rw [uIoc_of_le zero_le_one] at hr
    rw [← dist_eq_norm]
    have hr' := Ioc_subset_Icc_self hr
    refine (h _ ⟨slide_mem u v hr',mem_univ _⟩ _ ⟨slide_mem u' v' hr',mem_univ _⟩).trans
      (mul_le_mul_of_nonneg_left ?_ hK)
    rw [Prod.dist_eq]
    exact max_le ((slide_gap _ _ _ _ hr').trans (le_add_of_nonneg_right dist_nonneg))
      (le_add_of_nonneg_left (add_nonneg dist_nonneg dist_nonneg))
  simpa only [sub_zero,abs_one,mul_one] using intervalIntegral.norm_integral_le_of_norm_le_const hb

end Critical.Shield.RollingNoise.Six
