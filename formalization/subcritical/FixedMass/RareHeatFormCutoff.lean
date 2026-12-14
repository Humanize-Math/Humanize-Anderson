import FixedMass.RareHeatFormSmooth
import FixedMass.RareGlobalIntegrationByParts

/-! Expanding compact cutoffs extend the heat form estimate to smooth
functions with square-integrable weak derivatives. -/

open Filter Function MeasureTheory PAM4D Set TopologicalSpace
open scoped BigOperators ContDiff ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

set_option maxHeartbeats 850000
set_option maxRecDepth 3000

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩

private def rareCutoffTest (g : Coordinates 4 → ℝ) (hg : ContDiff ℝ ∞ g) (n : ℕ) : RareWeakPDETest where
  value := fun x => g x*rareExpandingCutoff n x
  smooth := hg.mul (rareExpandingCutoff_contDiff n)
  compact := (rareExpandingCutoff_compact n).mul_left

private theorem rareCutoffTest_asLp_tendsto (g : Coordinates 4 → ℝ) (hg : ContDiff ℝ ∞ g)
    (hL : MemLp g 2 volume) :
    Tendsto (fun n => (rareCutoffTest g hg n).asLp) atTop (𝓝 (hL.toLp g)) := by
  let k := rareCutoffTest g hg
  let u := hL.toLp g
  have hgSq : Integrable (fun x => (g x)^2) := (memLp_two_iff_integrable_sq hL.aestronglyMeasurable).1 hL
  let F (n : ℕ) (x : Coordinates 4) := ((k n).value x-g x)^2
  have hBound (n : ℕ) (x : Coordinates 4) : ‖F n x‖ ≤ 4*(g x)^2 := by
    change ‖(g x*rareExpandingCutoff n x-g x)^2‖ ≤ _
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h : ‖g x*rareExpandingCutoff n x-g x‖ ≤ 2*‖g x‖ :=
      (norm_sub_le (g x*rareExpandingCutoff n x) (g x)).trans (by
      rw [norm_mul]
      have h := mul_le_mul_of_nonneg_left (rareExpandingCutoff_abs_le n x) (norm_nonneg (g x))
      simp only [mul_one] at h
      linarith only [h])
    have hSq := pow_le_pow_left₀ (norm_nonneg _) h 2
    simpa only [Real.norm_eq_abs,sq_abs,mul_pow,show (2:ℝ)^2=4 by norm_num] using hSq
  have hPt (x : Coordinates 4) : Tendsto (fun n => F n x) atTop (𝓝 0) := by
    simpa only [F,k,rareCutoffTest,mul_one,sub_self,zero_pow (by decide : (2:ℕ) ≠ 0)] using
      (((rareExpandingCutoff_tendsto x).const_mul (g x)).sub_const (g x)).pow 2
  have hA := tendsto_integral_filter_of_dominated_convergence (fun x => 4*(g x)^2)
    (.of_forall fun n => (((k n).smooth.continuous.sub hg.continuous).pow 2).aestronglyMeasurable)
    (.of_forall fun n => .of_forall (hBound n)) (hgSq.const_mul 4) (.of_forall hPt)
  have hSq : Tendsto (fun n => ‖(k n).asLp-u‖^2) atTop (𝓝 0) := by
    rw [integral_zero] at hA
    refine hA.congr' (.of_forall fun n => ?_)
    change (∫ x,F n x) = ‖(k n).asLp-u‖^2
    rw [← rareL2_integral_sq]
    apply integral_congr_ae
    have hk : ⇑(k n).asLp =ᵐ[(volume : Measure (Coordinates 4))] (k n).value := MemLp.coeFn_toLp _
    filter_upwards [hk,hL.coeFn_toLp,Lp.coeFn_sub (k n).asLp u] with x h₁ h₂ h₃
    change F n x = ((k n).asLp-u) x ^ 2
    rw [h₃,Pi.sub_apply,h₁,h₂]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Function.comp_def,Real.sqrt_zero,Real.sqrt_sq (norm_nonneg _)] using
    (Real.continuous_sqrt.continuousAt.tendsto.comp hSq)

private theorem rareCutoffTest_derivative_tendsto (g : Coordinates 4 → ℝ) (hg : ContDiff ℝ ∞ g)
    (d : Coordinates 4) (hL : MemLp g 2 volume) (hD : MemLp (rareDirectionalDerivative d g) 2 volume) :
    Tendsto (fun n => ∫ x,(rareDirectionalDerivative d (rareCutoffTest g hg n).value x)^2) atTop
      (𝓝 (∫ x,(rareDirectionalDerivative d g x)^2)) := by
  let D := rareDirectionalDerivative d g
  let χ := rareExpandingCutoff
  let T (n : ℕ) := rareDirectionalDerivative d (χ n)
  let F (n : ℕ) := rareDirectionalDerivative d (rareCutoffTest g hg n).value
  have hEq (n : ℕ) (x : Coordinates 4) : F n x = D x*χ n x+g x*T n x := by
    have h := (((hg.differentiable (by simp) x).hasFDerivAt).mul
      (((rareExpandingCutoff_contDiff n).differentiable (by simp) x).hasFDerivAt)).fderiv
    change fderiv ℝ (fun y => g y*χ n y) x d = _
    rw [h,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
      smul_eq_mul,smul_eq_mul]
    unfold D T rareDirectionalDerivative
    ring
  obtain ⟨C,hC,hCB⟩ := rareExpandingCutoff_directional_bound d
  have hAbs (n : ℕ) (x : Coordinates 4) : ‖T n x‖ ≤ C :=
    (hCB n x).trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (rareCutoffScale_le_one n) hC)
  have hDom (n : ℕ) (x : Coordinates 4) : ‖(F n x)^2‖ ≤ 2*(D x)^2+2*C^2*(g x)^2 := by
    have h₁ : ‖D x*χ n x‖ ≤ ‖D x‖ := by
      rw [norm_mul]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (rareExpandingCutoff_abs_le n x) (norm_nonneg (D x))
    have h₂ : ‖g x*T n x‖ ≤ C*‖g x‖ := by
      rw [norm_mul,mul_comm C]
      exact mul_le_mul_of_nonneg_left (hAbs n x) (norm_nonneg _)
    have h : ‖F n x‖ ≤ ‖D x‖+C*‖g x‖ := by
      rw [hEq]
      exact (norm_add_le _ _).trans (add_le_add h₁ h₂)
    have hSq := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    calc
      _ = ‖F n x‖^2 := by rw [Real.norm_eq_abs,sq_abs]
      _ ≤ (‖D x‖+C*‖g x‖)^2 := hSq
      _ ≤ 2*(D x)^2+2*C^2*(g x)^2 := by
        have h₃ := sq_nonneg (‖D x‖-C*‖g x‖)
        rw [Real.norm_eq_abs,Real.norm_eq_abs] at h₃ ⊢
        nlinarith only [h₃,sq_abs (D x),sq_abs (g x),
          congrArg (fun z : ℝ => C^2*z) (sq_abs (g x))]
  have hDt (x : Coordinates 4) : Tendsto (fun n => T n x) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (.of_forall fun _ => norm_nonneg _)
      (.of_forall fun n => hCB n x)
    simpa only [mul_zero] using rareCutoffScale_tendsto.const_mul C
  have hPt (x : Coordinates 4) : Tendsto (fun n => (F n x)^2) atTop (𝓝 ((D x)^2)) := by
    simp_rw [hEq]
    simpa only [mul_one,mul_zero,add_zero] using (((rareExpandingCutoff_tendsto x).const_mul (D x)).add
      ((hDt x).const_mul (g x))).pow 2
  have hiD : Integrable (fun x => (D x)^2) := (memLp_two_iff_integrable_sq hD.aestronglyMeasurable).1 hD
  have hiG : Integrable (fun x => (g x)^2) := (memLp_two_iff_integrable_sq hL.aestronglyMeasurable).1 hL
  exact tendsto_integral_filter_of_dominated_convergence (fun x => 2*(D x)^2+2*C^2*(g x)^2)
    (.of_forall fun n => ((rareDirectionalDerivative_contDiff (rareCutoffTest g hg n).smooth d).continuous.pow 2).aestronglyMeasurable)
    (.of_forall fun n => .of_forall (hDom n))
    ((hiD.const_mul 2).add (hiG.const_mul (2*C^2))) (.of_forall hPt)

theorem rare_heat_defect_form_le_gradient_of_smooth {g : Coordinates 4 → ℝ}
    (hg : ContDiff ℝ ∞ g) (hL : MemLp g 2 volume)
    (hD : ∀ i : Fin 4, MemLp (rareDirectionalDerivative (Pi.single i (1 : ℝ)) g) 2 volume) :
    let u := hL.toLp g
    ‖u‖^2-⟪u,rareEuclideanHeatAtTime 1 u⟫_ℝ ≤
      gradientEnergy4 (fun i => rareDirectionalDerivative (Pi.single i (1 : ℝ)) g) := by
  intro u
  let k := rareCutoffTest g hg
  have hL₂ := rareCutoffTest_asLp_tendsto g hg hL
  have hE : Tendsto (fun n => gradientEnergy4 (fun i =>
      rareDirectionalDerivative (Pi.single i (1 : ℝ)) (k n).value)) atTop
      (𝓝 (gradientEnergy4 (fun i => rareDirectionalDerivative (Pi.single i (1 : ℝ)) g))) :=
    tendsto_finset_sum _ (fun i _ => rareCutoffTest_derivative_tendsto g hg _ hL (hD i))
  have hH : Tendsto (fun n => rareEuclideanHeatAtTime 1 (k n).asLp) atTop
      (𝓝 (rareEuclideanHeatAtTime 1 u)) :=
    (rareEuclideanHeatAtTime 1).continuous.continuousAt.tendsto.comp hL₂
  have hQ : Tendsto (fun n => ‖(k n).asLp‖^2-⟪(k n).asLp,rareEuclideanHeatAtTime 1 (k n).asLp⟫_ℝ)
      atTop (𝓝 (‖u‖^2-⟪u,rareEuclideanHeatAtTime 1 u⟫_ℝ)) := (hL₂.norm.pow 2).sub (hL₂.inner hH)
  exact le_of_tendsto_of_tendsto' hQ hE (fun n => rare_heat_defect_form_le_gradient_of_test (k n))

end FixedMass
