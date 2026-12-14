import FixedMass.RareSmoothFormTruncation
import FixedMass.RareGlobalIntegrationByParts
import FixedMass.RareL2TestConvergence
import FixedMass.RareMollifierStrongConvergence

/-! Testing a smooth H² function with its genuine symmetric truncation.
A smooth monotone approximation justifies the truncation gradient. -/

open Filter Function MeasureTheory PAM4D Set TopologicalSpace
open scoped BigOperators ContDiff ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

set_option maxHeartbeats 650000
set_option maxRecDepth 3000

theorem rareDirectionalDerivative_smoothFormTruncate {K a : ℝ} (ha : 0 < a)
    {u : Coordinates 4 → ℝ} (hu : ContDiff ℝ ∞ u) (d x : Coordinates 4) :
    rareDirectionalDerivative d (rareSmoothFormTruncate K a ∘ u) x =
      rareSmoothFormTruncateSlope K a (u x)*rareDirectionalDerivative d u x := by
  have h := (hasDerivAt_rareSmoothFormTruncate K ha (u x)).comp_hasFDerivAt x
    ((hu.differentiable (by simp) x).hasFDerivAt)
  change fderiv ℝ (rareSmoothFormTruncate K a ∘ u) x d = _
  rw [h.fderiv,ContinuousLinearMap.smul_apply,smul_eq_mul]
  rfl

private theorem hasWeakGradient4_congr_ae_real {u v : Coordinates 4 → ℝ}
    {du dv : Fin 4 → Coordinates 4 → ℝ}
    (hU : u =ᵐ[(volume : Measure (Coordinates 4))] v)
    (hD : ∀ i, du i =ᵐ[(volume : Measure (Coordinates 4))] dv i)
    (h : hasWeakGradient4 u du) : hasWeakGradient4 v dv := by
  intro i f hf hc
  have hL : (∫ x,u x*fderiv ℝ f x (Pi.single i 1)) = ∫ x,v x*fderiv ℝ f x (Pi.single i 1) :=
    integral_congr_ae (hU.mono fun x hx => congrArg (· * fderiv ℝ f x (Pi.single i 1)) hx)
  have hR : (∫ x,du i x*f x) = ∫ x,dv i x*f x :=
    integral_congr_ae ((hD i).mono fun x hx => congrArg (· * f x) hx)
  rw [← hL,← hR]
  exact h i f hf hc

theorem rare_smooth_truncation_energy
    {u : Coordinates 4 → ℝ} (hu : ContDiff ℝ ∞ u) (hu₂ : MemLp u 2 volume)
    (hD : ∀ i : Fin 4, MemLp (rareDirectionalDerivative (Pi.single i 1) u) 2 volume)
    (hD₂ : ∀ i : Fin 4, MemLp (rareDirectionalDerivative (Pi.single i 1)
      (rareDirectionalDerivative (Pi.single i 1) u)) 2 volume)
    {K : ℝ} (hK : 0 ≤ K) :
    ∃ du : Fin 4 → EuclideanRealL2,
      hasWeakGradient4 (rareFormTruncateL2 K hK (hu₂.toLp u)) (fun i => du i) ∧
      gradientEnergy4 (fun i => du i) ≤ ∫ x,rareStrongNegLaplacian u x*rareFormTruncate K (u x) := by
  let a (n : ℕ) := (1/2 : ℝ)^n
  have ha (n : ℕ) : 0 < a n := by dsimp [a]; positivity
  have hA : Tendsto a atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  let e (i : Fin 4) : Coordinates 4 := Pi.single i 1
  let U : EuclideanRealL2 := hu₂.toLp u
  let T (n : ℕ) := rareSmoothFormTruncate K (a n)
  let v (n : ℕ) := rareRealL2Map (rareSmoothFormTruncate_lipschitz hK (ha n))
    (rareSmoothFormTruncate_zero K (a n)) U
  let v₀ := rareFormTruncateL2 K hK U
  let w (n : ℕ) := T n ∘ u
  have hw (n : ℕ) : ContDiff ℝ ∞ (w n) := (rareSmoothFormTruncate_contDiff K (ha n)).comp hu
  have hT (n : ℕ) : ⇑(v n) =ᵐ[(volume : Measure (Coordinates 4))] w n :=
    (rareRealL2Map_coe _ _ U).trans (hu₂.coeFn_toLp.mono fun x hx => congrArg (T n) hx)
  have hV₀ : ⇑v₀ =ᵐ[(volume : Measure (Coordinates 4))] fun x => rareFormTruncate K (u x) :=
    (rareFormTruncateL2_coe K hK U).trans (hu₂.coeFn_toLp.mono fun x hx => congrArg (rareFormTruncate K) hx)
  have hw₂ (n : ℕ) : MemLp (w n) 2 volume := (Lp.memLp (v n)).ae_eq (hT n)
  have hDw₂ (n : ℕ) (i : Fin 4) : MemLp (rareDirectionalDerivative (e i) (w n)) 2 volume := by
    refine (hD i).norm.mono' (rareDirectionalDerivative_contDiff (hw n) _).continuous.aestronglyMeasurable
      (.of_forall fun x => ?_)
    rw [show w n = rareSmoothFormTruncate K (a n) ∘ u from rfl,rareDirectionalDerivative_smoothFormTruncate (ha n) hu,
      norm_mul,Real.norm_of_nonneg (rareSmoothFormTruncateSlope_bounds hK (ha n) (u x)).1]
    exact (mul_le_mul_of_nonneg_right (rareSmoothFormTruncateSlope_bounds hK (ha n) (u x)).2
      (norm_nonneg _)).trans_eq (one_mul _)
  let dv (n : ℕ) (i : Fin 4) : EuclideanRealL2 := (hDw₂ n i).toLp (rareDirectionalDerivative (e i) (w n))
  have hGrad (n : ℕ) : hasWeakGradient4 (v n) (fun i => dv n i) := by
    refine hasWeakGradient4_congr_ae_real (hT n).symm
      (fun i => ((hDw₂ n i).coeFn_toLp).symm) ?_
    intro i f hf hc
    exact integral_directionalDerivative_mul_test_eq (hw n) hf hc (e i)
  have hVae : ∀ᵐ x ∂(volume : Measure (Coordinates 4)), Tendsto (fun n => v n x) atTop (𝓝 (v₀ x)) := by
    filter_upwards [ae_all_iff.2 hT,hV₀] with x hx hx₀
    rw [hx₀]
    exact (tendsto_rareSmoothFormTruncate_of_tendsto_zero hA hK (u x)).congr' (.of_forall fun n => (hx n).symm)
  have hSqI (n : ℕ) : Integrable (fun x => |v n x|^2) := by
    simpa only [sq_abs] using rareEuclideanL2_integrable_sq (v n)
  have hVbound (n : ℕ) : (∫ x,|v n x|^2) ≤ ∫ x,|v₀ x|^2 := by
    refine integral_mono_ae (hSqI n) (by simpa only [sq_abs] using rareEuclideanL2_integrable_sq v₀) ?_
    filter_upwards [hT n,hV₀] with x hx hx₀
    rw [hx,hx₀]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_rareSmoothFormTruncate_le hK (ha n) (u x)) 2
  have hDist := tendsto_integral_abs_sub_pow_of_ae_and_pow_bound (fun n x => v n x) (⇑v₀)
    (k := 2) (.inr rfl) (fun n => (Lp.memLp (v n)).aestronglyMeasurable)
    (Lp.memLp v₀).aestronglyMeasurable hSqI
    (by simpa only [sq_abs] using rareEuclideanL2_integrable_sq v₀) hVae hVbound
  have hSq : Tendsto (fun n => ‖v n-v₀‖^2) atTop (𝓝 0) := by
    refine hDist.congr' (.of_forall fun n => ?_)
    change (∫ x,|v n x-v₀ x|^2) = ‖v n-v₀‖^2
    rw [← rareL2_integral_sq]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (v n) v₀] with x hx
    rw [hx,Pi.sub_apply,sq_abs]
  have hV : Tendsto v atTop (𝓝 v₀) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa only [Function.comp_def,Real.sqrt_zero,Real.sqrt_sq (norm_nonneg _)] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp hSq)
  have hLap : MemLp (rareStrongNegLaplacian u) 2 volume :=
    (memLp_finset_sum' Finset.univ fun i _ => hD₂ i).neg
  let F := rareStrongNegLaplacian u
  have hEn (n : ℕ) : ∑ i, ‖dv n i‖ ^ (2 : ℕ) ≤ ∫ x,v n x*F x := by
    rw [show (∫ x,v n x*F x) = ∫ x,w n x*F x by
      apply integral_congr_ae
      filter_upwards [hT n] with x hx
      rw [hx]]
    have hEnergy (i : Fin 4) : ‖dv n i‖ ^ (2 : ℕ) ≤ ∫ x,rareDirectionalDerivative (e i) u x*
        rareDirectionalDerivative (e i) (w n) x := by
      rw [← rareL2_integral_sq,show (∫ x,(dv n i x)^2) =
        ∫ x,(rareDirectionalDerivative (e i) (w n) x)^2 by
          apply integral_congr_ae
          filter_upwards [(hDw₂ n i).coeFn_toLp] with x hx
          rw [hx]]
      refine integral_mono_ae ((memLp_two_iff_integrable_sq (hDw₂ n i).aestronglyMeasurable).1 (hDw₂ n i))
        ((hD i).integrable_mul (hDw₂ n i)) (.of_forall fun x => ?_)
      change (rareDirectionalDerivative (e i) (w n) x)^2 ≤
        rareDirectionalDerivative (e i) u x * rareDirectionalDerivative (e i) (w n) x
      rw [show w n = rareSmoothFormTruncate K (a n) ∘ u from rfl,
        rareDirectionalDerivative_smoothFormTruncate (ha n) hu,mul_pow]
      have h := rareSmoothFormTruncateSlope_bounds hK (ha n) (u x)
      refine (mul_le_mul_of_nonneg_right
        (by nlinarith only [mul_nonneg h.1 (sub_nonneg.mpr h.2)] :
          (rareSmoothFormTruncateSlope K (a n) (u x))^2 ≤ rareSmoothFormTruncateSlope K (a n) (u x))
        (sq_nonneg (rareDirectionalDerivative (e i) u x))).trans_eq ?_
      ring
    refine (Finset.sum_le_sum (fun i _ => hEnergy i)).trans_eq ?_
    let D₂ (i : Fin 4) := rareDirectionalDerivative (e i) (rareDirectionalDerivative (e i) u)
    have hParts (i : Fin 4) : (∫ x,rareDirectionalDerivative (e i) u x*
        rareDirectionalDerivative (e i) (w n) x) = -(∫ x,D₂ i x*w n x) :=
      integral_directionalDerivative_mul_global_eq (rareDirectionalDerivative_contDiff hu (e i))
        (hw n) (e i) (hD i) (hw₂ n) (hD₂ i) (hDw₂ n i)
    have hSum : (∑ i : Fin 4, ∫ x,rareDirectionalDerivative (e i) u x*
        rareDirectionalDerivative (e i) (w n) x) = -(∑ i : Fin 4, ∫ x,D₂ i x*w n x) := by
      simp_rw [hParts,Finset.sum_neg_distrib]
    rw [hSum]
    change -(∑ i : Fin 4, ∫ x,D₂ i x*w n x) = ∫ x,w n x*(-∑ i : Fin 4,D₂ i x)
    have hInt (i : Fin 4) : Integrable (fun x => w n x*D₂ i x) := (hw₂ n).integrable_mul (hD₂ i)
    simp_rw [mul_neg,Finset.mul_sum,integral_neg,integral_finset_sum _ (fun i _ => hInt i)]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => integral_congr_ae (.of_forall fun x => mul_comm _ _)
  have hLim := tendsto_integral_fixedTest_mul_L2 v v₀ hV F hLap
  obtain ⟨du,hWeak,hEnergy⟩ :=
    hasWeakGradient4_of_L2_limit_energy_bound v v₀ hV dv hGrad _ _ hLim (.of_forall hEn)
  refine ⟨du,hWeak,hEnergy.trans_eq ?_⟩
  apply integral_congr_ae
  filter_upwards [hV₀] with x hx
  rw [hx,mul_comm]

end FixedMass
