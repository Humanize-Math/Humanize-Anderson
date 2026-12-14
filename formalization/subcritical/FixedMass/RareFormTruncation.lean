import FixedMass.RareWeakGradientClosure
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Scalar and L² truncations for the limiting energy argument. -/

open Filter Function MeasureTheory PAM4D Set TopologicalSpace
open scoped BigOperators ENNReal NNReal Topology FixedMass

noncomputable section
namespace FixedMass

set_option maxHeartbeats 450000
set_option maxRecDepth 3000

def rareFormTruncate (K t : ℝ) : ℝ := max (-K) (min t K)

theorem continuous_rareFormTruncate (K : ℝ) : Continuous (rareFormTruncate K) :=
  continuous_const.max (continuous_id.min continuous_const)

theorem monotone_rareFormTruncate (K : ℝ) : Monotone (rareFormTruncate K) :=
  fun _ _ h => max_le_max le_rfl (min_le_min h le_rfl)

theorem rareFormTruncate_of_abs_le {K t : ℝ} (h : |t| ≤ K) : rareFormTruncate K t = t := by
  have h' := abs_le.mp h
  rw [rareFormTruncate,min_eq_left h'.2,max_eq_right h'.1]

theorem abs_rareFormTruncate (K t : ℝ) (hK : 0 ≤ K) :
    |rareFormTruncate K t| = min |t| K := by
  by_cases ht : 0 ≤ t
  · rw [rareFormTruncate,max_eq_right ((neg_nonpos.mpr hK).trans (le_min ht hK)),
      abs_of_nonneg (le_min ht hK),abs_of_nonneg ht]
  · have ht' : t ≤ 0 := le_of_not_ge ht
    rw [rareFormTruncate,min_eq_left (ht'.trans hK),abs_of_nonpos (max_le (neg_nonpos.mpr hK) ht'),
      abs_of_nonpos ht']
    by_cases h : -K ≤ t
    · rw [max_eq_right h,min_eq_left (by linarith : -t ≤ K)]
    · have h' : t ≤ -K := le_of_not_ge h
      rw [max_eq_left h',min_eq_right (by linarith : K ≤ -t),neg_neg]

theorem rareFormTruncate_mul_self (K t : ℝ) (hK : 0 ≤ K) :
    t*rareFormTruncate K t = |t| *min |t| K := by
  rw [← abs_rareFormTruncate K t hK,← abs_mul]
  refine (abs_of_nonneg ?_).symm
  have h₀ : rareFormTruncate K 0 = 0 := rareFormTruncate_of_abs_le (by simpa only [abs_zero] using hK)
  by_cases ht : 0 ≤ t
  · have h := monotone_rareFormTruncate K ht
    rw [h₀] at h
    exact mul_nonneg ht h
  · have ht' : t ≤ 0 := le_of_not_ge ht
    have h := monotone_rareFormTruncate K ht'
    rw [h₀] at h
    exact mul_nonneg_of_nonpos_of_nonpos ht' h

theorem lipschitzWith_rareFormTruncate (K : ℝ) : LipschitzWith 1 (rareFormTruncate K) :=
  (LipschitzWith.id.min_const K).const_max (-K)

theorem abs_rareFormTruncate_sub_le (K s t : ℝ) :
    |rareFormTruncate K s-rareFormTruncate K t| ≤ |s-t| := by
  simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using (lipschitzWith_rareFormTruncate K).dist_le_mul s t

theorem abs_rareFormTruncate_sub_self_le {K : ℝ} (hK : 0 ≤ K) (t : ℝ) :
    |rareFormTruncate K t-t| ≤ |t| := by
  by_cases h : |t| ≤ K
  · rw [rareFormTruncate_of_abs_le h,sub_self,abs_zero]
    exact abs_nonneg _
  · by_cases ht : 0 ≤ t
    · have hKt : K ≤ t := (le_of_not_ge h).trans_eq (abs_of_nonneg ht)
      rw [rareFormTruncate,min_eq_right hKt,max_eq_right (by linarith : -K ≤ K),
        abs_of_nonpos (sub_nonpos.mpr hKt),abs_of_nonneg ht]
      linarith
    · have ht' : t ≤ 0 := le_of_not_ge ht
      have hKt : t ≤ -K := by
        have h' := le_of_not_ge h
        rw [abs_of_nonpos ht'] at h'
        linarith
      rw [rareFormTruncate,min_eq_left (ht'.trans hK),max_eq_left hKt,
        abs_of_nonneg (sub_nonneg.mpr hKt),abs_of_nonpos ht']
      linarith

theorem memLp_rareFormTruncate (K : ℝ) (hK : 0 ≤ K) (u : EuclideanRealL2) :
    MemLp (fun x => rareFormTruncate K (u x)) 2 (volume : Measure (Coordinates 4)) := by
  refine (Lp.memLp u).norm.mono' ((continuous_rareFormTruncate K).comp_aestronglyMeasurable
    (Lp.memLp u).aestronglyMeasurable) (.of_forall fun x => ?_)
  rw [Real.norm_eq_abs,abs_rareFormTruncate K _ hK,Real.norm_eq_abs]
  exact min_le_left _ _

def rareFormTruncateL2 (K : ℝ) (hK : 0 ≤ K) (u : EuclideanRealL2) : EuclideanRealL2 :=
  (memLp_rareFormTruncate K hK u).toLp (fun x => rareFormTruncate K (u x))

theorem rareFormTruncateL2_coe (K : ℝ) (hK : 0 ≤ K) (u : EuclideanRealL2) :
    ⇑(rareFormTruncateL2 K hK u) =ᵐ[(volume : Measure (Coordinates 4))] fun x => rareFormTruncate K (u x) :=
  (memLp_rareFormTruncate K hK u).coeFn_toLp

theorem norm_rareFormTruncateL2_sub_le (K : ℝ) (hK : 0 ≤ K) (u v : EuclideanRealL2) :
    ‖rareFormTruncateL2 K hK u-rareFormTruncateL2 K hK v‖ ≤ ‖u-v‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [rareFormTruncateL2_coe K hK u,rareFormTruncateL2_coe K hK v,Lp.coeFn_sub u v,
    Lp.coeFn_sub (rareFormTruncateL2 K hK u) (rareFormTruncateL2 K hK v)]
    with x hu hv hUV hDiff
  rw [hDiff,hUV,Pi.sub_apply,Pi.sub_apply,hu,hv,Real.norm_eq_abs,Real.norm_eq_abs]
  exact abs_rareFormTruncate_sub_le _ _ _

theorem continuous_rareFormTruncateL2 (K : ℝ) (hK : 0 ≤ K) : Continuous (rareFormTruncateL2 K hK) :=
  (LipschitzWith.of_dist_le_mul fun u v => by
    simpa only [dist_eq_norm,NNReal.coe_one,one_mul] using norm_rareFormTruncateL2_sub_le K hK u v :
      LipschitzWith 1 (rareFormTruncateL2 K hK)).continuous

theorem tendsto_rareFormTruncate_atTop (t : ℝ) :
    Tendsto (fun n : ℕ => rareFormTruncate (n : ℝ) t) atTop (𝓝 t) := by
  obtain ⟨N,hN⟩ := exists_nat_ge |t|
  refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N,fun n hn => ?_⟩)
  exact (rareFormTruncate_of_abs_le (hN.trans (by exact_mod_cast hn))).symm

theorem tendsto_rareFormTruncateL2_atTop (u : EuclideanRealL2) :
    Tendsto (fun n : ℕ => rareFormTruncateL2 n (Nat.cast_nonneg n) u) atTop (𝓝 u) := by
  let F (n : ℕ) (x : Coordinates 4) := (rareFormTruncate (n : ℝ) (u x)-u x)^2
  have hU := (Lp.memLp u).aestronglyMeasurable
  have hF (n : ℕ) : AEStronglyMeasurable (F n) (volume : Measure (Coordinates 4)) :=
    ((((continuous_rareFormTruncate _).comp_aestronglyMeasurable hU).sub hU).pow 2)
  have hDom (n : ℕ) (x : Coordinates 4) : ‖F n x‖ ≤ (u x)^2 := by
    change ‖(rareFormTruncate (n : ℝ) (u x)-u x)^2‖ ≤ _
    rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs (rareFormTruncate (n : ℝ) (u x)-u x),← sq_abs (u x)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_rareFormTruncate_sub_self_le (Nat.cast_nonneg n) (u x)) 2
  have hPt : ∀ᵐ x ∂(volume : Measure (Coordinates 4)), Tendsto (fun n => F n x) atTop (𝓝 0) := by
    refine .of_forall fun x => ?_
    simpa only [F,sub_self,zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      ((tendsto_rareFormTruncate_atTop (u x)).sub_const (u x)).pow 2
  have hInt : Tendsto (fun n => ∫ x,F n x) atTop (𝓝 0) := by
    simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence
      (fun x => (u x)^2) (.of_forall hF) (.of_forall fun n => .of_forall (hDom n))
      (rareEuclideanL2_integrable_sq u) hPt
  have hSq : Tendsto (fun n : ℕ => ‖rareFormTruncateL2 n (Nat.cast_nonneg n) u-u‖^2) atTop (𝓝 0) := by
    refine hInt.congr' (.of_forall fun n => ?_)
    change (∫ x,F n x) = ‖rareFormTruncateL2 n (Nat.cast_nonneg n) u-u‖^2
    rw [← rareL2_integral_sq]
    apply integral_congr_ae
    filter_upwards [rareFormTruncateL2_coe n (Nat.cast_nonneg n) u,
      Lp.coeFn_sub (rareFormTruncateL2 n (Nat.cast_nonneg n) u) u] with x hx hSub
    change F n x = ((rareFormTruncateL2 n (Nat.cast_nonneg n) u-u) x)^2
    rw [hSub,Pi.sub_apply,hx]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Function.comp_def,Real.sqrt_zero,Real.sqrt_sq (norm_nonneg _)] using
    (Real.continuous_sqrt.continuousAt.tendsto.comp hSq)

end FixedMass
