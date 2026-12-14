import FixedMass.RareApproximateIdentity
import FixedMass.RareFormTruncation

/-! Strong L¹ and L² approximation by the actual compact positive
mollifier. -/

open Filter Function MeasureTheory PAM4D Set TopologicalSpace
open scoped BigOperators ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

set_option maxHeartbeats 550000
set_option maxRecDepth 3000

private theorem rareFormTruncate_abs_sub_add_abs {K : ℝ} (hK : 0 ≤ K) (t : ℝ) :
    |t-rareFormTruncate K t|+|rareFormTruncate K t| = |t| := by
  by_cases h : |t| ≤ K
  · rw [rareFormTruncate_of_abs_le h,sub_self,abs_zero,zero_add]
  · by_cases ht : 0 ≤ t
    · have hKt : K ≤ t := (le_of_not_ge h).trans_eq (abs_of_nonneg ht)
      rw [rareFormTruncate,min_eq_right hKt,max_eq_right (by linarith : -K ≤ K),
        abs_of_nonneg (sub_nonneg.mpr hKt),abs_of_nonneg hK,abs_of_nonneg ht,sub_add_cancel]
    · have ht' : t ≤ 0 := le_of_not_ge ht
      have hKt : t ≤ -K := by
        have h' := le_of_not_ge h
        rw [abs_of_nonpos ht'] at h'
        linarith
      rw [rareFormTruncate,min_eq_left (ht'.trans hK),max_eq_left hKt,
        abs_of_nonpos (sub_nonpos.mpr hKt),abs_of_nonpos (neg_nonpos.mpr hK),abs_of_nonpos ht']
      ring

private theorem rareFormTruncate_pow_bound {K : ℝ} (hK : 0 ≤ K) (t : ℝ) {k : ℕ} (hk : k = 1 ∨ k = 2) :
    |t-rareFormTruncate K t|^k+|rareFormTruncate K t|^k ≤ |t|^k := by
  rw [← rareFormTruncate_abs_sub_add_abs hK t]
  rcases hk with rfl | rfl
  · simp only [pow_one,le_refl]
  · nlinarith only [mul_nonneg (abs_nonneg (t-rareFormTruncate K t)) (abs_nonneg (rareFormTruncate K t))]

private theorem abs_sub_pow_le_two_sum (a b c : ℝ) {k : ℕ} (hk : k = 1 ∨ k = 2) :
    |a-c|^k ≤ 2*(|a-b|^k+|b-c|^k) := by
  have h := abs_sub_le a b c
  rcases hk with rfl | rfl
  · simp only [pow_one]
    linarith only [h,abs_nonneg (a-b),abs_nonneg (b-c)]
  · refine (pow_le_pow_left₀ (abs_nonneg _) h 2).trans ?_
    nlinarith only [sq_nonneg (|a-b|-|b-c|)]

theorem tendsto_integral_abs_sub_pow_of_ae_and_pow_bound {X : Type*} [MeasurableSpace X] {ν : Measure X}
    (f : ℕ → X → ℝ) (u : X → ℝ) {k : ℕ} (hk : k = 1 ∨ k = 2)
    (hF : ∀ n, AEStronglyMeasurable (f n) ν) (hU : AEStronglyMeasurable u ν)
    (hFn : ∀ n, Integrable (fun x => |f n x|^k) ν) (hUn : Integrable (fun x => |u x|^k) ν)
    (hAe : ∀ᵐ x ∂ν, Tendsto (fun n => f n x) atTop (𝓝 (u x)))
    (hBound : ∀ n, (∫ x,|f n x|^k ∂ν) ≤ ∫ x,|u x|^k ∂ν) :
    Tendsto (fun n => ∫ x,|f n x-u x|^k ∂ν) atTop (𝓝 0) := by
  let g (n : ℕ) (x : X) := rareFormTruncate |u x| (f n x)
  have hAbs {v : X → ℝ} (hv : AEStronglyMeasurable v ν) :
      AEStronglyMeasurable (fun x => |v x|) ν := continuous_abs.comp_aestronglyMeasurable hv
  have hg (n : ℕ) : AEStronglyMeasurable (g n) ν := (hAbs hU).neg.sup ((hF n).inf (hAbs hU))
  have hgBound (n : ℕ) (x : X) : |g n x| ≤ |u x| :=
    (abs_rareFormTruncate _ _ (abs_nonneg _)).trans_le (min_le_right _ _)
  have hgA : ∀ᵐ x ∂ν, Tendsto (fun n => g n x) atTop (𝓝 (u x)) := hAe.mono fun x hx => by
    simpa only [g,Function.comp_def,rareFormTruncate_of_abs_le (le_refl |u x|)] using
      ((continuous_rareFormTruncate |u x|).continuousAt.tendsto.comp hx)
  have hgL : Tendsto (fun n => ∫ x,|g n x|^k ∂ν) atTop (𝓝 (∫ x,|u x|^k ∂ν)) :=
    tendsto_integral_filter_of_dominated_convergence (fun x => |u x|^k)
      (.of_forall fun n => (hAbs (hg n)).pow _) (.of_forall fun n => .of_forall fun x => by
        change ‖|g n x|^k‖ ≤ _
        rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hgBound n x) _)
      hUn (hgA.mono fun x hx => hx.abs.pow k)
  have hgI (n : ℕ) : Integrable (fun x => |g n x|^k) ν :=
    hUn.mono' ((hAbs (hg n)).pow _) (.of_forall fun x => by
      rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hgBound n x) _)
  have hDiffI (n : ℕ) : Integrable (fun x => |f n x-g n x|^k) ν :=
    (hFn n).mono' ((hAbs ((hF n).sub (hg n))).pow _) (.of_forall fun x => by
      rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)]
      exact pow_le_pow_left₀ (abs_nonneg _) (by
        rw [abs_sub_comm]
        exact abs_rareFormTruncate_sub_self_le (abs_nonneg _) _) _)
  have hLeft : Tendsto (fun n => ∫ x,|f n x-g n x|^k ∂ν) atTop (𝓝 0) := by
    have hC : Tendsto (fun _ : ℕ => ∫ x,|u x|^k ∂ν) atTop (𝓝 (∫ x,|u x|^k ∂ν)) :=
      tendsto_const_nhds
    have h := hC.sub hgL
    rw [sub_self] at h
    refine squeeze_zero' (.of_forall fun _ => integral_nonneg (fun _ => pow_nonneg (abs_nonneg _) _)) ?_ h
    refine .of_forall fun n => ?_
    have hh := integral_mono_ae ((hDiffI n).add (hgI n)) (hFn n)
      (.of_forall fun x => rareFormTruncate_pow_bound (abs_nonneg _) (f n x) hk)
    simp only [Pi.add_apply,integral_add (hDiffI n) (hgI n)] at hh
    linarith only [hh,hBound n]
  have hgDiffBound (n : ℕ) (x : X) : |g n x-u x|^k ≤ (2 : ℝ)^k*|u x|^k := by
    rw [← mul_pow,two_mul]
    exact pow_le_pow_left₀ (abs_nonneg _)
      ((abs_sub _ _).trans (add_le_add_right (hgBound n x) _)) _
  have hgDiffI (n : ℕ) : Integrable (fun x => |g n x-u x|^k) ν :=
    (hUn.const_mul ((2 : ℝ)^k)).mono' ((hAbs ((hg n).sub hU)).pow _) (.of_forall fun x => by
      rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)]
      exact hgDiffBound n x)
  have hRight : Tendsto (fun n => ∫ x,|g n x-u x|^k ∂ν) atTop (𝓝 0) := by
    have hPt : ∀ᵐ x ∂ν, Tendsto (fun n => |g n x-u x|^k) atTop (𝓝 0) :=
      hgA.mono fun x hx => by
        have hk₀ : k ≠ 0 := by rcases hk with rfl | rfl <;> decide
        simpa only [sub_self,abs_zero,zero_pow hk₀] using (hx.sub_const (u x)).abs.pow k
    simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence
      (fun x => (2 : ℝ)^k*|u x|^k) (.of_forall fun n => (hgDiffI n).aestronglyMeasurable)
      (.of_forall fun n => .of_forall fun x => by
        rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)]
        exact hgDiffBound n x)
      (hUn.const_mul _) hPt
  have hBoth := (hLeft.add hRight).const_mul 2
  simp only [add_zero,mul_zero] at hBoth
  refine squeeze_zero' (.of_forall fun _ => integral_nonneg (fun _ => pow_nonneg (abs_nonneg _) _)) ?_ hBoth
  refine .of_forall fun n => ?_
  let H (x : X) := 2*(|f n x-g n x|^k+|g n x-u x|^k)
  have hI : Integrable H ν := ((hDiffI n).add (hgDiffI n)).const_mul 2
  have hD (x : X) : |f n x-u x|^k ≤ H x := abs_sub_pow_le_two_sum _ _ _ hk
  have hT : Integrable (fun x => |f n x-u x|^k) ν :=
    hI.mono' ((hAbs ((hF n).sub hU)).pow _) (.of_forall fun x => by
      rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)]
      exact hD x)
  refine (integral_mono_ae hT hI (.of_forall hD)).trans_eq ?_
  rw [show (∫ x,H x ∂ν) = 2*(∫ x,(|f n x-g n x|^k+|g n x-u x|^k) ∂ν) by
    exact integral_const_mul 2 _, integral_add (hDiffI n) (hgDiffI n)]

theorem tendsto_rareMollify_L1 {u : Coordinates 4 → ℝ} (hu : Integrable u) :
    Tendsto (fun n => ∫ x,‖rareMollify (rareMollifier n) u x-u x‖) atTop (𝓝 0) := by
  simpa only [pow_one,Real.norm_eq_abs] using tendsto_integral_abs_sub_pow_of_ae_and_pow_bound
    (fun n => rareMollify (rareMollifier n) u) u (k := 1) (.inl rfl)
    (fun n => (rareMollify_integrable_of_integrable hu n).aestronglyMeasurable)
    hu.aestronglyMeasurable
    (fun n => by simpa only [pow_one,Real.norm_eq_abs] using (rareMollify_integrable_of_integrable hu n).norm)
    (by simpa only [pow_one,Real.norm_eq_abs] using hu.norm)
    (rareMollify_ae_tendsto u hu.locallyIntegrable)
    (fun n => by simpa only [pow_one,Real.norm_eq_abs] using integral_norm_rareMollify_le hu n)

theorem tendsto_rareMollifierL2 (u : EuclideanRealL2) : Tendsto (fun n => rareMollifierL2 n u) atTop (𝓝 u) := by
  have hU : LocallyIntegrable (⇑u) volume := (Lp.memLp u).locallyIntegrable (by norm_num)
  have hA := tendsto_integral_abs_sub_pow_of_ae_and_pow_bound (fun n => rareMollify (rareMollifier n) u)
    (⇑u) (k := 2) (.inr rfl)
    (fun n => (continuousDiff_rareMollify (rareMollifier_contDiff n)
      (rareMollifier_hasCompactSupport n) hU).continuous.aestronglyMeasurable)
    (Lp.memLp u).aestronglyMeasurable
    (fun n => by simpa only [sq_abs] using (rareMollify_integrable_sq_bound u n).1)
    (by simpa only [sq_abs] using rareEuclideanL2_integrable_sq u)
    (rareMollify_ae_tendsto u hU)
    (fun n => by simpa only [sq_abs] using (rareMollify_integrable_sq_bound u n).2)
  have hSq : Tendsto (fun n => ‖rareMollifierL2 n u-u‖^2) atTop (𝓝 0) := by
    refine hA.congr' (.of_forall fun n => ?_)
    change (∫ x,|rareMollify (rareMollifier n) u x-u x|^2) = ‖rareMollifierL2 n u-u‖^2
    rw [← rareL2_integral_sq]
    apply integral_congr_ae
    filter_upwards [rareMollifierL2_coe n u,Lp.coeFn_sub (rareMollifierL2 n u) u] with x hx hSub
    rw [hSub,Pi.sub_apply,hx,sq_abs]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Function.comp_def,Real.sqrt_zero,Real.sqrt_sq (norm_nonneg _)] using
    (Real.continuous_sqrt.continuousAt.tendsto.comp hSq)

end FixedMass
