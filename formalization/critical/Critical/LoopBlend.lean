import Critical.LoopWeight
import Mathlib.Analysis.Convolution

/-! Compactly supported probability densities whose transforms
give the two contractions of the microscopic variance. -/
noncomputable section
namespace Critical.TwoLoop.Return
open Filter MeasureTheory Set
open scoped Topology
set_option maxHeartbeats 410000
variable {T U K D : ℝ} {f g : ℝ → ℝ}
open PAM4D FixedMass
local notation "X" => Coordinates 4
variable (m : UnitTorusMollifier) {t : ℝ}

theorem density_support : HasCompactSupport m.φ := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : X) m.radius) ?_
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  exact le_of_not_gt (fun h => hx (m.support _ h))

def pair : UnitTorusMollifier where
  φ := convolution m.φ m.φ (ContinuousLinearMap.mul ℝ ℝ) volume
  radius := 2*m.radius
  bound := m.bound
  radius_nonneg := mul_nonneg (by norm_num) m.radius_nonneg
  support := by
    intro x hx
    rw [convolution_mul]
    have he (y : X) : m.φ y * m.φ (x-y) = 0 := by
      by_cases hy : m.radius < ‖y‖
      · rw [m.support y hy,zero_mul]
      have hh := norm_add_le (x-y) y
      rw [sub_add_cancel] at hh
      rw [m.support (x-y) (by linarith only [hx,hy,hh]),mul_zero]
    simp_rw [he]
    simp
  bounded := by
    intro x
    rw [convolution_mul,abs_of_nonneg (integral_nonneg (fun y =>
      mul_nonneg (m.nonneg y) (m.nonneg (x-y))))]
    refine (integral_mono_of_nonneg (Eventually.of_forall (fun y =>
      mul_nonneg (m.nonneg y) (m.nonneg (x-y)))) ((density_int m).mul_const m.bound)
      (Eventually.of_forall (fun y => mul_le_mul_of_nonneg_left
        ((le_abs_self _).trans (m.bounded _)) (m.nonneg y)))).trans_eq ?_
    rw [integral_mul_const,m.mass,one_mul]
  smooth := (density_support m).contDiff_convolution_right _
    (density_int m).locallyIntegrable m.smooth
  even := fun _ => convolution_neg_of_neg_eq _ (Eventually.of_forall m.even)
    (Eventually.of_forall m.even)
  nonneg := fun _ => integral_nonneg (fun y => mul_nonneg (m.nonneg y) (m.nonneg _))
  mass := by
    rw [integral_convolution _ (density_int m) (density_int m),m.mass]
    exact one_mul _

def blend : UnitTorusMollifier where
  φ := fun x => ((pair m).φ x + (pair (pair m)).φ x) / 2
  radius := 4*m.radius
  bound := m.bound
  radius_nonneg := mul_nonneg (by norm_num) m.radius_nonneg
  support := by
    intro x hx
    rw [(pair m).support x (by change 2*m.radius < _;linarith only [hx,m.radius_nonneg]),
      (pair (pair m)).support x (by change 2*(2*m.radius) < _;linarith only [hx])]
    norm_num
  bounded := by
    intro x
    have h := abs_add_le ((pair m).φ x) ((pair (pair m)).φ x)
    have h₁ : |(pair m).φ x| ≤ m.bound := (pair m).bounded x
    have h₂ : |(pair (pair m)).φ x| ≤ m.bound := (pair (pair m)).bounded x
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [h,h₁,h₂]
  smooth := ((pair m).smooth.add (pair (pair m)).smooth).div_const _
  even := by intro x;rw [(pair m).even,(pair (pair m)).even]
  nonneg := fun x => div_nonneg (add_nonneg ((pair m).nonneg x)
    ((pair (pair m)).nonneg x)) (by norm_num)
  mass := by
    rw [integral_div,integral_add (density_int _) (density_int _),
      (pair m).mass,(pair (pair m)).mass]
    norm_num

end Critical.TwoLoop.Return
