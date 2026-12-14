import PAM4D.TorusDysonTime

/-! Jointly measurable literal compact Dyson operators for continuous
random torus potentials. -/

open Filter Function MeasureTheory Set
open scoped BigOperators ENNReal ContinuousMap

noncomputable section

namespace PAM4D

variable {Ω : Type*} [MeasurableSpace Ω] {L : ℝ} [Fact (0 < L)]

def compactTorusContinuousDyson (U : C(PAMTorus L, ℂ)) (t : ℝ) :
    PhysicalTorusL2 L →L[ℂ] PhysicalTorusL2 L :=
  compactTorusDysonOperatorPositive U.continuous.measurable (M := ‖U‖) (norm_nonneg _)
    (fun x => U.norm_coe_le_norm x) t

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 600000 in
/-- The physical compact Dyson path is jointly strongly measurable
in the continuous potential sample and time. -/
theorem compactTorusContinuousDyson_joint_stronglyMeasurable (A : Ω → C(PAMTorus L, ℂ))
    (hA : StronglyMeasurable A) :
    StronglyMeasurable (fun z : Ω × ℝ => compactTorusContinuousDyson (A z.1) z.2) := by
  let μ : Measure (PAMTorus L) := volume
  letI : MeasurableSpace.CountablyGenerated (PAMTorus L) := BorelSpace.countablyGenerated
  let K (z : Ω × ℝ × PAMTorus L × PAMTorus L) :=
    if 0 < z.2.1 then compactTorusDysonKernel (A z.1) z.2.1 z.2.2 else 0
  have hEval : Measurable (Function.uncurry fun ω x => A ω x) := by
    have hX : StronglyMeasurable (fun z : Ω × PAMTorus L => z.2) := measurable_snd.stronglyMeasurable
    exact (continuous_eval.comp_stronglyMeasurable
      ((hA.comp_measurable measurable_fst).prodMk hX)).measurable
  have hKA := bridgeDysonKernelAbsolute_family_measurable μ (compactTorusHeatTransition L)
    compactTorusHeatTransition_joint_measurable (fun ω x => A ω x) hEval
  have hKAEq (z : Ω × ℝ × PAMTorus L × PAMTorus L) :
      bridgeDysonKernelAbsolute μ (compactTorusHeatTransition L) (A z.1) z.2 = K z := by
    have hs (ht : 0 < z.2.1) :
        Summable (fun n => ‖bridgeDysonTerm μ (compactTorusHeatTransition L)
          (A z.1) n z.2.1 z.2.2.1 z.2.2.2‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun n => compactTorus_bridgeDysonTerm_bound (A z.1) (norm_nonneg _)
          (fun x => (A z.1).norm_coe_le_norm x) n ht z.2.2.1 z.2.2.2)
        ((Real.summable_pow_div_factorial (‖A z.1‖ * z.2.1)).mul_left _)
    exact bridgeDysonKernelAbsolute_eq μ (compactTorusHeatTransition L) (A z.1) z.2 hs
  have hK : Measurable K := by simpa only [hKAEq] using hKA
  let I : ((Ω × ℝ) × (PAMTorus L × PAMTorus L)) ≃ᵐ Ω × ℝ × PAMTorus L × PAMTorus L :=
    MeasurableEquiv.prodAssoc
  let G (z : (Ω × ℝ) × (PAMTorus L × PAMTorus L)) := K (I z)
  have hG : Measurable G := hK.comp I.measurable
  have hGApply (v : Ω × ℝ) (z : PAMTorus L × PAMTorus L) :
      G (v,z) = if 0 < v.2 then compactTorusDysonKernel (A v.1) v.2 z else 0 := rfl
  obtain ⟨C,hC,hHeat⟩ := periodHeat4Real_uniform
  let B (z : Ω × ℝ) := C * (z.2⁻¹ ^ 2 + L⁻¹ ^ 4) * Real.exp (‖A z.1‖ * z.2)
  have hB (z : Ω × ℝ) : 0 ≤ B z := by dsimp [B]; positivity
  have hBound (v : Ω × ℝ) (z : PAMTorus L × PAMTorus L) : ‖G (v,z)‖ ≤ B v := by
    change ‖if 0 < v.2 then compactTorusDysonKernel (A v.1) v.2 z else 0‖ ≤ _
    split_ifs with ht
    · exact (compactTorusDysonKernel_norm_bound (A v.1) (norm_nonneg _)
        (fun x => (A v.1).norm_coe_le_norm x) ht z).trans (mul_le_mul_of_nonneg_right
        (hHeat (Fact.out : 0 < L) ht _) (Real.exp_nonneg _))
    · simpa only [norm_zero] using hB v
  let hm (v : Ω × ℝ) : Measurable (fun z => G (v,z)) :=
    hG.comp (measurable_const.prodMk measurable_id)
  let T (v : Ω × ℝ) := boundedIntegralKernelOperator (μ := μ) (hm v) (hB v) (hBound v)
  have hT : StronglyMeasurable T :=
    stronglyMeasurable_boundedIntegralKernelOperator_family (μ := μ) hG hB hBound
  have hEq : (fun v : Ω × ℝ => compactTorusContinuousDyson (A v.1) v.2) = T := by
    funext v
    unfold compactTorusContinuousDyson compactTorusDysonOperatorPositive
    split_ifs with ht
    · ext f : 1
      apply Lp.ext
      filter_upwards [compactTorusDysonOperator_coe (A v.1).continuous.measurable (norm_nonneg (A v.1))
          (fun x => (A v.1).norm_coe_le_norm x) ht f,
        boundedIntegralKernelOperator_coe (hm v) (hB v) (hBound v) f] with x hx hTx
      rw [hx, show T v f x = _ from hTx]
      simp only [boundedIntegralKernelFn, hGApply, if_pos ht]
    · ext f : 1
      apply Lp.ext
      filter_upwards [Lp.coeFn_zero ℂ 2 μ,
        boundedIntegralKernelOperator_coe (hm v) (hB v) (hBound v) f] with x hx hTx
      change (0 : PhysicalTorusL2 L) x = T v f x
      rw [show (0 : PhysicalTorusL2 L) x = 0 from hx, show T v f x = _ from hTx]
      simp only [boundedIntegralKernelFn, hGApply, if_neg ht, zero_mul, integral_zero]
  rwa [hEq]

end PAM4D
