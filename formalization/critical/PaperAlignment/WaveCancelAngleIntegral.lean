import PaperAlignment.WaveCancelAngleGrad
import PaperAlignment.WaveCancelAngleMass

/-! Differentiation of angular entries under the integral against an
arbitrary integrable function, with a bound uniform along the segment. -/
noncomputable section
namespace Critical.TwoLoop.Return.FinitePart
open Filter MeasureTheory Set Metric PAM4D FixedMass Modes
open scoped Topology ContDiff ComplexConjugate Matrix
set_option maxHeartbeats 850000
local notation "X" => Coordinates 4
variable (m n : UnitTorusMollifier) {t : ℝ} {Q : Entries} {f : X → ℝ} {B : ℝ}

theorem angleGrad_meas (Q : Entries) (i j : Fin 4) : Measurable (angleGrad Q i j) := by
  have hc : Continuous angleLine :=
    (exponent_cont.comp (continuous_const.prodMk continuous_id)).neg
  have hs : Continuous (fun x => (angleLine x).comp (fderiv ℝ dualTable Q)) :=
    hc.clm_comp continuous_const
  have hm : Measurable (fun x => -((matrixForm (tensor Q)⁻¹ x)^2)⁻¹) := by
    unfold matrixForm
    fun_prop
  exact ((measurable_pi_apply i).mul (measurable_pi_apply j)).smul (hm.smul hs.measurable)

theorem moment_differential (hf : Integrable f) (hQ : Q ∈ interior) (i j : Fin 4) :
    HasFDerivAt (fun Q => moment Q f i j) (∫ x, f x • angleGrad Q i j x) Q := by
  obtain ⟨B,hB,hb⟩ := angle_uniform dualTable_smooth
  obtain ⟨ε,hε,he⟩ := Metric.isOpen_iff.mp interior_open Q hQ
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜:=ℝ)
    (F:=fun R x => ratioEntry R i j x * f x) (F':=fun R x=> f x • angleGrad R i j x) hε
    ?_ (ratio_int hf hQ i j)
    (hf.aestronglyMeasurable.smul (angleGrad_meas Q i j).aestronglyMeasurable)
    ?_ (hf.abs.mul_const (16*B)) ?_
  · filter_upwards [interior_open.mem_nhds hQ] with R hR using
      (ratio_int hf hR i j).aestronglyMeasurable
  · refine .of_forall fun x R hR => ?_
    refine (norm_smul_le (f x) (angleGrad R i j x)).trans ?_
    rw [Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((angle_gradient_bound (he hR) i j x).trans
      (mul_le_mul_of_nonneg_left (hb R (he hR)).2 (by norm_num))) (abs_nonneg _)
  exact .of_forall fun x R hR => (angle_gradient (he hR) i j x).mul_const (f x)

theorem moment_gradient_bound (hQ : Q ∈ interior) (ht : t ∈ Icc (0:ℝ) 1) (i j : Fin 4) :
    ‖fderiv ℝ (fun Q => moment Q (direction m n t ht) i j) Q‖ ≤ 64*‖fderiv ℝ dualTable Q‖ := by
  have hf := (direction_zero m n ht).1
  rw [(moment_differential hf hQ i j).fderiv]
  refine (norm_integral_le_of_norm_le (hf.abs.mul_const (16*‖fderiv ℝ dualTable Q‖))
    (.of_forall fun x => ?_)).trans ?_
  · refine (norm_smul_le (direction m n t ht x) (angleGrad Q i j x)).trans ?_
    rw [Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (angle_gradient_bound hQ i j x) (abs_nonneg _)
  rw [integral_mul_const]
  refine (mul_le_mul_of_nonneg_right (direction_total m n ht) (by positivity)).trans_eq ?_
  ring

end Critical.TwoLoop.Return.FinitePart
end