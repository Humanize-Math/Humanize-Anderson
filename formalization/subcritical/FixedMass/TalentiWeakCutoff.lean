import FixedMass.TalentiCore
import FixedMass.TalentiWeakFatou
import FixedMass.RareGlobalIntegrationByParts

/-! Remove compact support from the smooth Talenti inequality by expanding
cutoffs. The derivative of the cutoff vanishes in the energy limit. -/

open Filter MeasureTheory PAM4D
open scoped ContDiff ENNReal Topology

namespace FixedMass

set_option maxHeartbeats 650000 in
private theorem talenti_cutoff_component {g : Coordinates 4 → ℝ} (hg : ContDiff ℝ ∞ g)
    (d : Coordinates 4) (hL : MemLp g 2 volume)
    (hD : MemLp (rareDirectionalDerivative d g) 2 volume) :
    Tendsto (fun n ↦ ∫ x, (rareDirectionalDerivative d
      (fun y ↦ g y * rareExpandingCutoff n y) x)^2) atTop
        (𝓝 (∫ x, (rareDirectionalDerivative d g x)^2)) := by
  let χ := rareExpandingCutoff
  let D := rareDirectionalDerivative d g
  let T (n : ℕ) := rareDirectionalDerivative d (χ n)
  let A (n : ℕ) := rareDirectionalDerivative d (fun y ↦ g y * χ n y)
  have hA (n : ℕ) (x : Coordinates 4) : A n x = D x * χ n x + g x * T n x := by
    have h := ((hg.differentiable (by simp) x).hasFDerivAt.mul
      ((rareExpandingCutoff_contDiff n).differentiable (by simp) x).hasFDerivAt).fderiv
    change fderiv ℝ (fun y ↦ g y * rareExpandingCutoff n y) x d = _
    rw [h, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
    unfold D T χ rareDirectionalDerivative
    ring
  obtain ⟨C, hC, hbound⟩ := rareExpandingCutoff_directional_bound d
  have hlim (x : Coordinates 4) : Tendsto (fun n ↦ T n x) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) (.of_forall fun n ↦ hbound n x)
    simpa only [mul_zero] using rareCutoffScale_tendsto.const_mul C
  have hpt (x : Coordinates 4) : Tendsto (fun n ↦ (A n x)^2) atTop (𝓝 ((D x)^2)) := by
    simp_rw [hA]
    simpa only [mul_one, mul_zero, add_zero] using
      (((rareExpandingCutoff_tendsto x).const_mul (D x)).add ((hlim x).const_mul (g x))).pow 2
  have hdom (n : ℕ) (x : Coordinates 4) :
      ‖(A n x)^2‖ ≤ 2*((D x)^2 + (g x)^2*C^2) := by
    have hs (a b : ℝ) (ha : ‖a‖ ≤ b) : a^2 ≤ b^2 := by
      simpa only [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (norm_nonneg _) ha 2
    have hT : ‖T n x‖ ≤ C := (hbound n x).trans
      (mul_le_of_le_one_right hC (rareCutoffScale_le_one n))
    rw [Real.norm_of_nonneg (sq_nonneg _), hA]
    refine add_sq_le.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) zero_le_two)
    · rw [mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg _) (by
        simpa using hs _ _ (rareExpandingCutoff_abs_le n x))
    · rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (hs _ _ hT) (sq_nonneg _)
  have hiD : Integrable (fun x ↦ (D x)^2) :=
    (memLp_two_iff_integrable_sq hD.aestronglyMeasurable).mp hD
  have hiG : Integrable (fun x ↦ (g x)^2) :=
    (memLp_two_iff_integrable_sq hL.aestronglyMeasurable).mp hL
  exact tendsto_integral_filter_of_dominated_convergence (fun x ↦ 2*((D x)^2 + (g x)^2*C^2))
    (.of_forall fun n ↦ ((rareDirectionalDerivative_contDiff
      (hg.mul (rareExpandingCutoff_contDiff n)) d).continuous.pow 2).aestronglyMeasurable)
    (.of_forall fun n ↦ .of_forall (hdom n))
    ((hiD.add (hiG.mul_const (C^2))).const_mul 2) (.of_forall hpt)

theorem talenti_smooth_of_smooth_compact {S : ℝ} (hS : 0 < S)
    (h : ∀ u : Coordinates 4 → ℝ, ContDiff ℝ ∞ u → HasCompactSupport u →
      S * Real.sqrt (∫ x, (u x)^4) ≤ gradientEnergy4 (fun i x ↦ fderiv ℝ u x (Pi.single i 1)))
    {g : Coordinates 4 → ℝ}
    (hg : ContDiff ℝ ∞ g) (hL : MemLp g 2 volume)
    (hD : ∀ i : Fin 4, MemLp (rareDirectionalDerivative (Pi.single i (1 : ℝ)) g) 2 volume) :
    MemLp g 4 volume ∧ S * Real.sqrt (∫ x, g x ^ 4) ≤
      gradientEnergy4 (fun i ↦ rareDirectionalDerivative (Pi.single i (1 : ℝ)) g) := by
  let v (n : ℕ) (x : Coordinates 4) := g x * rareExpandingCutoff n x
  let E (f : Coordinates 4 → ℝ) :=
    gradientEnergy4 (fun i ↦ rareDirectionalDerivative (Pi.single i (1 : ℝ)) f)
  have hv (n : ℕ) : ContDiff ℝ ∞ (v n) := hg.mul (rareExpandingCutoff_contDiff n)
  have hc (n : ℕ) : HasCompactSupport (v n) := (rareExpandingCutoff_compact n).mul_left
  have hpt (x : Coordinates 4) : Tendsto (fun n ↦ v n x) atTop (𝓝 (g x)) := by
    simpa only [mul_one] using (rareExpandingCutoff_tendsto x).const_mul (g x)
  have hE : Tendsto (fun n ↦ E (v n)) atTop (𝓝 (E g)) :=
    tendsto_finset_sum _ (fun i _ ↦ talenti_cutoff_component hg _ hL (hD i))
  exact talenti_fourth_fatou hS g v hL.aestronglyMeasurable
    (fun n ↦ (hv n).continuous.memLp_of_hasCompactSupport (hc n)) (.of_forall hpt)
    (fun n ↦ E (v n)) (E g)
    (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hE
    (fun n ↦ h (v n) (hv n) (hc n))

end FixedMass
