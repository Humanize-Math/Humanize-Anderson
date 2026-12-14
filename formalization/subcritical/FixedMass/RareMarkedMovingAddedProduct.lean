import FixedMass.RareMarkedCellTail
import FixedMass.RareMarkedPhysicalReplacement

/-! Replacing the physical moving solution by the marked response
inside each fixed addition term. -/

open Filter Function MeasureTheory Metric PAM4D Set
open scoped BigOperators ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

set_option maxHeartbeats 850000
set_option maxRecDepth 3000

private theorem rareAddedPotential_integrable_pair (A : Set (Coordinates 4)) (η B : ℝ)
    (u v : EuclideanRealL2) : Integrable (fun x => rareAddedPotential A η B x*(u x*v x)) := by
  let F (x : Coordinates 4) := u x*v x
  have hF : Integrable F := (Lp.memLp u).integrable_mul (Lp.memLp v)
  let E := rareAddedRegion A (2*B*η)
  have hE := rareAddedRegion_measurable A (2*B*η)
  refine ((hF.const_mul (2*η⁻¹ ^ (2 : ℕ))).indicator hE).congr (.of_forall fun x => ?_)
  change E.indicator (fun x => 2*η⁻¹ ^ (2 : ℕ)*F x) x = rareAddedPotential A η B x*F x
  by_cases hx : x ∈ E
  · rw [indicator_of_mem hx,rareAddedPotential,indicator_of_mem hx]
  · rw [indicator_of_not_mem hx,rareAddedPotential,indicator_of_not_mem hx,zero_mul]

theorem abs_integral_rareAddedPotential_pair_le (A : Set (Coordinates 4)) (η B : ℝ)
    (u v : EuclideanRealL2) :
    |∫ x,rareAddedPotential A η B x*(u x*v x)| ≤ 2*η⁻¹ ^ (2 : ℕ)*‖u‖*‖v‖ := by
  let E := rareAddedRegion A (2*B*η)
  have hE := rareAddedRegion_measurable A (2*B*η)
  have hEq : (∫ x,rareAddedPotential A η B x*(u x*v x)) = 2*η⁻¹ ^ (2 : ℕ)*(∫ x in E,u x*v x) := by
    rw [← integral_const_mul,← integral_indicator hE]
    apply integral_congr_ae
    refine .of_forall fun x => ?_
    change rareAddedPotential A η B x*(u x*v x) =
      E.indicator (fun x => 2*η⁻¹ ^ (2 : ℕ)*(u x*v x)) x
    by_cases hx : x ∈ E
    · rw [indicator_of_mem hx,rareAddedPotential]
      exact congrArg (· *(u x*v x)) (indicator_of_mem hx _)
    · rw [indicator_of_not_mem hx,rareAddedPotential]
      rw [show (rareAddedRegion A (2*B*η)).indicator (fun _ => 2*η⁻¹ ^ (2 : ℕ)) x = 0 from
        indicator_of_not_mem hx _,zero_mul]
  rw [hEq,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*η⁻¹ ^ (2 : ℕ))]
  have hUv : |∫ x in E,u x*v x| ≤ ∫ x in E,|u x*v x| := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
      (μ := (volume : Measure (Coordinates 4)).restrict E) (fun x => u x*v x)
  have hMass (a : EuclideanRealL2) : Real.sqrt (∫ x in E,(a x)^2) ≤ ‖a‖ := by
    refine (Real.sqrt_le_sqrt (integral_mono_measure Measure.restrict_le_self
      (.of_forall fun x => sq_nonneg _) (rareEuclideanL2_integrable_sq a))).trans_eq ?_
    rw [rareL2_integral_sq,Real.sqrt_sq (norm_nonneg _)]
  have hPair : |∫ x in E,u x*v x| ≤ ‖u‖*‖v‖ :=
    hUv.trans ((rare_cell_integral_abs_mul_le E u v).trans
      (mul_le_mul (hMass u) (hMass v) (Real.sqrt_nonneg _) (norm_nonneg _)))
  exact (mul_le_mul_of_nonneg_left hPair (by positivity : 0 ≤ 2*η⁻¹ ^ (2 : ℕ))).trans_eq (by ring)

theorem tendsto_rareMarkedAddedPotential_replace_right
    (A : ℕ → Set (Coordinates 4)) (η : ℕ → ℝ) {η₀ B C : ℝ}
    (hη₀ : 0 < η₀) (hη : Tendsto η atTop (𝓝 η₀))
    (w z z' : ℕ × ℕ → EuclideanRealL2) (hW : ∀ᶠ p in rareIteratedLimit, ‖w p‖ ≤ C)
    (hZ : Tendsto (fun p => ‖z p-z' p‖) rareIteratedLimit (𝓝 0)) :
    Tendsto (fun p => |(∫ x,rareAddedPotential (A p.2) (η p.2) B x*(w p x*z p x))-
      (∫ x,rareAddedPotential (A p.2) (η p.2) B x*(w p x*z' p x))|) rareIteratedLimit (𝓝 0) := by
  let a := 2*(η₀/2)⁻¹ ^ (2 : ℕ)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hAmplitude : ∀ᶠ p in rareIteratedLimit, 2*(η p.2)⁻¹ ^ (2 : ℕ) ≤ a := by
    apply Filter.eventually_curry_iff.2
    refine .of_forall fun _ => ?_
    refine (hη.eventually (lt_mem_nhds (half_lt_self hη₀))).mono fun n hn => ?_
    have hInv := inv_anti₀ (half_pos hη₀) hn.le
    have hηn : 0 < η n := (half_pos hη₀).trans hn
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr hηn.le) hInv 2) (by norm_num)
  have hDom : Tendsto (fun p => (a*C)*‖z p-z' p‖) rareIteratedLimit (𝓝 0) := by
    simpa only [mul_zero] using hZ.const_mul (a*C)
  refine squeeze_zero' (.of_forall fun _ => abs_nonneg _) ?_ hDom
  filter_upwards [hAmplitude,hW] with p ha' hw
  let V := rareAddedPotential (A p.2) (η p.2) B
  have hEq : (∫ x,V x*(w p x*z p x))-(∫ x,V x*(w p x*z' p x)) =
      ∫ x,V x*(w p x*(z p-z' p) x) := by
    rw [← integral_sub (rareAddedPotential_integrable_pair _ _ _ _ _)
      (rareAddedPotential_integrable_pair _ _ _ _ _)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (z p) (z' p)] with x hx
    change V x*(w p x*z p x)-V x*(w p x*z' p x) = V x*(w p x*(z p-z' p) x)
    rw [hx,Pi.sub_apply]
    ring
  change |(∫ x,V x*(w p x*z p x))-(∫ x,V x*(w p x*z' p x))| ≤ _
  rw [hEq]
  exact (abs_integral_rareAddedPotential_pair_le _ _ _ _ _).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul ha' hw (norm_nonneg _) ha) (norm_nonneg _))

end FixedMass
