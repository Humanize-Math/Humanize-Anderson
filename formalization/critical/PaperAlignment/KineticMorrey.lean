import PaperAlignment.KineticPhysicalSolution
import Critical.AlarmMorreyRegular
import FixedMass.Talenti

/-! Transfer the physical concentration estimate to the isotropic coordinates. -/
noncomputable section
namespace Critical.Modes.Anisotropic
open PAM4D FixedMass MeasureTheory Matrix Filter
open Form (H V grad)
open scoped Matrix ENNReal InnerProductSpace
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 145000
set_option maxRecDepth 3100

variable {B : KineticMatrix} (h : B.det ≠ 0)
local notation "μ" => (volume : Measure X)




variable {u : H} {M ω : ℝ}

theorem morrey_pull
    (hc : ∀ (y : X) {r : ℝ}, 0 < r →
      (∫ t in Metric.closedBall y r, (u t)^2) ≤ M*r^(2*ω))
    (y : X) {r : ℝ} (hr : 0 < r) :
    (∫ t in Metric.closedBall y r, (unitary h u t)^2) ≤
      (M*(‖(change h).toContinuousLinearMap‖+1)^(2*ω))*r^(2*ω) := by
  let T := (change h).toContinuousLinearMap
  let a := ‖T‖+1
  have ha : 0 < a := by unfold a; positivity
  let E := Metric.closedBall y r
  let D := Metric.closedBall (change h y) (a*r)
  let g := D.indicator (fun x => (u x)^2)
  have hi : Integrable g μ := (Lp.memLp u).integrable_sq.indicator Metric.isClosed_closedBall.measurableSet
  have he : ∀ x ∈ E, change h x ∈ D := by
    intro x hx
    have hh : ‖x-y‖ ≤ r := by simpa only [Metric.mem_closedBall,dist_eq_norm,E] using hx
    change T x ∈ Metric.closedBall (T y) (a*r)
    rw [Metric.mem_closedBall,dist_eq_norm,← map_sub]
    exact (T.le_opNorm _).trans (mul_le_mul (le_add_of_nonneg_right zero_le_one) hh
      (norm_nonneg _) ha.le)
  calc
    _ ≤ ∫ x, |B.det| * g (change h x) := by
      rw [← integral_indicator (s := E) Metric.isClosed_closedBall.measurableSet]
      refine integral_mono_ae ((Lp.memLp (unitary h u)).integrable_sq.indicator
        Metric.isClosed_closedBall.measurableSet) ((integrable_pull h hi).const_mul _) ?_
      filter_upwards [unitary_coe h u] with x hx
      by_cases hy : x ∈ E
      · simp only [Set.indicator_of_mem hy,hx,pullFun,mul_pow,jac_sq,g,Set.indicator_of_mem (he x hy),le_refl]
      · rw [Set.indicator_of_not_mem hy]
        exact mul_nonneg (abs_nonneg _) (Set.indicator_nonneg (fun _ _ => sq_nonneg _) _)
    _ = ∫ x in D, (u x)^2 := by
      rw [integral_const_mul,change_integral h g,mul_inv_cancel_left₀ (abs_pos.mpr h).ne']
      exact integral_indicator Metric.isClosed_closedBall.measurableSet
    _ ≤ M*(a*r)^(2*ω) := hc _ (mul_pos ha hr)
    _ = _ := by rw [Real.mul_rpow ha.le hr.le,← mul_assoc]

end Critical.Modes.Anisotropic
