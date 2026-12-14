import FixedMass.RareMarkedMovingAddedProduct
import FixedMass.RareMarkedLocalEnergy

/-! A compact cutoff on the marked probe removes the contribution of
points outside the region where the physical and lifted additions agree. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

set_option maxHeartbeats 850000
set_option maxRecDepth 3000

private theorem integrable_rare_bounded_mul_pair {a : Coordinates 4 → ℝ} (ha : Measurable a)
    {C : ℝ} (hC : 0 ≤ C) (hA : ∀ᵐ x ∂(volume : Measure (Coordinates 4)), ‖a x‖ ≤ C)
    (u v : EuclideanRealL2) : Integrable (fun x => a x*(u x*v x)) := by
  have hI : Integrable (fun x => u x*v x) := (Lp.memLp u).integrable_mul (Lp.memLp v)
  refine (hI.norm.const_mul C).mono' (ha.aestronglyMeasurable.mul hI.aestronglyMeasurable) ?_
  filter_upwards [hA] with x hx
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

theorem abs_integral_rare_bounded_mul_pair_le {a : Coordinates 4 → ℝ} (ha : Measurable a)
    {C : ℝ} (hC : 0 ≤ C) (hA : ∀ᵐ x ∂(volume : Measure (Coordinates 4)), ‖a x‖ ≤ C)
    (u v : EuclideanRealL2) :
    |∫ x,a x*(u x*v x)| ≤ C*‖u‖*‖v‖ := by
  have hI := integrable_rare_bounded_mul_pair ha hC hA u v
  have hUV : Integrable (fun x => u x*v x) := (Lp.memLp u).integrable_mul (Lp.memLp v)
  have hNorm : |∫ x,a x*(u x*v x)| ≤ ∫ x,‖a x*(u x*v x)‖ := by
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_integral_norm _
  have hInt : (∫ x,‖a x*(u x*v x)‖) ≤ C*(∫ x,|u x*v x|) := by
    rw [← integral_const_mul]
    refine integral_mono_ae hI.norm (hUV.abs.const_mul C) ?_
    filter_upwards [hA] with x hx
    rw [norm_mul,Real.norm_eq_abs (u x*v x)]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  have hR : (∫ x, |u x*v x|) ≤ ‖u‖*‖v‖ := by
    have h := rare_cell_integral_abs_mul_le (univ : Set (Coordinates 4)) u v
    rwa [setIntegral_univ,setIntegral_univ,setIntegral_univ,rareL2_integral_sq,rareL2_integral_sq,
      Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _)] at h
  exact (hNorm.trans (hInt.trans (mul_le_mul_of_nonneg_left hR hC))).trans_eq (by ring)

theorem tendsto_rareMarkedCutoff_exterior
    (W : ℕ × ℕ → EuclideanRealL2 →L[ℝ] EuclideanRealL2)
    (M : EuclideanRealL2 →L[ℝ] EuclideanRealL2) (k : EuclideanRealL2) (hK : M k = k)
    (hComm : Tendsto (fun p => M (W p k)-W p (M k)) rareIteratedLimit (𝓝 0)) :
    Tendsto (fun p => ‖W p k-M (W p k)‖) rareIteratedLimit (𝓝 0) := by
  have h := hComm.norm
  rw [norm_zero] at h
  simpa only [hK,norm_sub_rev] using h

theorem rareEuclideanCutoffMultiplication_eq_self_of_plateau
    {χ : Coordinates 4 → ℝ} (hχ : Measurable χ) (h₀ : ∀ x, 0 ≤ χ x) (h₁ : ∀ x, χ x ≤ 1)
    (u : EuclideanRealL2) (hU : ∀ᵐ x ∂(volume : Measure (Coordinates 4)), χ x ≠ 1 → u x = 0) :
    rareEuclideanCutoffMultiplication χ hχ h₀ h₁ u = u := by
  apply Lp.ext
  filter_upwards [hU,rareEuclideanCutoffMultiplication_coe χ hχ h₀ h₁ u] with x hx hValue
  rw [hValue]
  by_cases h : χ x = 1
  · rw [h,one_mul]
  · rw [hx h,mul_zero]

theorem tendsto_rareMarked_local_addition_compare
    (a b : ℕ × ℕ → Coordinates 4 → ℝ) (ha : ∀ p, Measurable (a p)) (hb : ∀ p, Measurable (b p))
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hBound : ∀ᶠ p in rareIteratedLimit, ∀ᵐ x ∂(volume : Measure (Coordinates 4)), ‖a p x-b p x‖ ≤ C)
    {χ : Coordinates 4 → ℝ} (hχ : Measurable χ) (h₀ : ∀ x, 0 ≤ χ x) (h₁ : ∀ x, χ x ≤ 1)
    (hEq : ∀ᶠ p in rareIteratedLimit, ∀ᵐ x ∂(volume : Measure (Coordinates 4)), χ x ≠ 0 → a p x = b p x)
    (w z : ℕ × ℕ → EuclideanRealL2) (hZ : ∀ᶠ p in rareIteratedLimit, ‖z p‖ ≤ D)
    (hW : Tendsto (fun p => ‖w p-rareEuclideanCutoffMultiplication χ hχ h₀ h₁ (w p)‖)
      rareIteratedLimit (𝓝 0)) :
    Tendsto (fun p => |∫ x,(a p x-b p x)*(w p x*z p x)|) rareIteratedLimit (𝓝 0) := by
  let M := rareEuclideanCutoffMultiplication χ hχ h₀ h₁
  have h := hW.const_mul (C*D)
  rw [mul_zero] at h
  refine squeeze_zero' (.of_forall fun _ => abs_nonneg _) ?_ h
  filter_upwards [hBound,hEq,hZ] with p hB hE hz
  have hDiff : (∫ x,(a p x-b p x)*(w p x*z p x)) =
      ∫ x,(a p x-b p x)*((w p-M (w p)) x*z p x) := by
    apply integral_congr_ae
    filter_upwards [hE,Lp.coeFn_sub (w p) (M (w p)),
      rareEuclideanCutoffMultiplication_coe χ hχ h₀ h₁ (w p)] with x he hDiff hx
    change (a p x-b p x)*(w p x*z p x) = (a p x-b p x)*((w p-M (w p)) x*z p x)
    rw [hDiff,Pi.sub_apply,hx]
    by_cases hχx : χ x = 0
    · rw [hχx,zero_mul,sub_zero]
    · rw [he hχx,sub_self,zero_mul,zero_mul]
  rw [hDiff]
  refine (abs_integral_rare_bounded_mul_pair_le ((ha p).sub (hb p)) hC hB
    (w p-M (w p)) (z p)).trans ?_
  exact (mul_le_mul_of_nonneg_left hz (mul_nonneg hC (norm_nonneg _))).trans_eq (by ring)

/-- A physical coefficient can be replaced by its local lifted version
when the marked test vanishes off the localization in the iterated limit. -/
theorem tendsto_rareMarked_local_addition_transfer
    (a b : ℕ × ℕ → Coordinates 4 → ℝ) (ha : ∀ p, Measurable (a p)) (hb : ∀ p, Measurable (b p))
    {C D E : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (haBound : ∀ᶠ p in rareIteratedLimit, ∀ᵐ x ∂(volume : Measure (Coordinates 4)), ‖a p x‖ ≤ C)
    (hbBound : ∀ᶠ p in rareIteratedLimit, ∀ᵐ x ∂(volume : Measure (Coordinates 4)), ‖b p x‖ ≤ D)
    {χ : Coordinates 4 → ℝ} (hχ : Measurable χ) (h₀ : ∀ x, 0 ≤ χ x) (h₁ : ∀ x, χ x ≤ 1)
    (hEq : ∀ᶠ p in rareIteratedLimit, ∀ᵐ x ∂(volume : Measure (Coordinates 4)), χ x ≠ 0 → a p x = b p x)
    (w z : ℕ × ℕ → EuclideanRealL2) (hZ : ∀ᶠ p in rareIteratedLimit, ‖z p‖ ≤ E)
    (hW : Tendsto (fun p => ‖w p-rareEuclideanCutoffMultiplication χ hχ h₀ h₁ (w p)‖)
      rareIteratedLimit (𝓝 0)) {l : ℝ}
    (h : Tendsto (fun p => ∫ x,b p x*(w p x*z p x)) rareIteratedLimit (𝓝 l)) :
    Tendsto (fun p => ∫ x,a p x*(w p x*z p x)) rareIteratedLimit (𝓝 l) := by
  have hBound : ∀ᶠ p in rareIteratedLimit, ∀ᵐ x ∂(volume : Measure (Coordinates 4)), ‖a p x-b p x‖ ≤ C+D := by
    filter_upwards [haBound,hbBound] with p hp hq
    filter_upwards [hp,hq] with x hx hy
    exact (norm_sub_le _ _).trans (add_le_add hx hy)
  have hDiff := tendsto_rareMarked_local_addition_compare a b ha hb (add_nonneg hC hD) hE
    hBound hχ h₀ h₁ hEq w z hZ hW
  have hErr : Tendsto (fun p => ∫ x,(a p x-b p x)*(w p x*z p x)) rareIteratedLimit (𝓝 0) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.1 hDiff ε hε] with p hp
    simpa only [Real.dist_eq,sub_zero,abs_abs] using hp
  have hSum := h.add hErr
  rw [add_zero] at hSum
  refine hSum.congr' ?_
  filter_upwards [haBound,hbBound] with p hp hq
  have hAl := integrable_rare_bounded_mul_pair (ha p) hC hp (w p) (z p)
  have hBl := integrable_rare_bounded_mul_pair (hb p) hD hq (w p) (z p)
  have hI : (∫ x,(a p x-b p x)*(w p x*z p x)) =
      (∫ x,a p x*(w p x*z p x)) - (∫ x,b p x*(w p x*z p x)) := by
    rw [← integral_sub hAl hBl]
    exact integral_congr_ae (.of_forall fun x => sub_mul _ _ _)
  change (∫ x,b p x*(w p x*z p x))+(∫ x,(a p x-b p x)*(w p x*z p x)) = _
  rw [hI]
  ring

end FixedMass
