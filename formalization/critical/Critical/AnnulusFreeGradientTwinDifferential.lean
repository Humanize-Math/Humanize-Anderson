import Critical.MaskMax
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section
namespace Critical.Shield
open scoped ContDiff ENat
open Metric
set_option maxHeartbeats 480000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {K L : ℝ}

/-- Uniform estimates on the actual range of the probes. -/
structure PairDifferential (f : E → ℝ) (K L : ℝ) : Prop where
  positive : 1 ≤ L
  bound : ∀ x, ‖x‖ ≤ K → ‖fderiv ℝ f x‖ ≤ L
  value : ∀ x y, ‖x‖ ≤ K → ‖y‖ ≤ K → ‖f x - f y‖ ≤ L*‖x-y‖
  slope : ∀ x y, ‖x‖ ≤ K → ‖y‖ ≤ K → ‖fderiv ℝ f x-fderiv ℝ f y‖ ≤ L*‖x-y‖

theorem pair_differential [FiniteDimensional ℝ E] (hf : ContDiff ℝ ∞ f) (K : ℝ) :
    ∃ L, PairDifferential f K L := by
  let S := closedBall (0:E) K
  have hc : IsCompact S := isCompact_closedBall _ _
  have hv : Convex ℝ S := convex_closedBall _ _
  have hd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (m:=1) (by
    change ((↑((1:ℕ∞)+1) : WithTop ℕ∞) ≤ ↑(⊤:ℕ∞))
    exact WithTop.coe_le_coe.mpr le_top)
  obtain ⟨A,hA⟩ := hc.exists_bound_of_continuousOn hd.continuous.continuousOn
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn
    (hd.continuous_fderiv le_rfl).continuousOn
  let L := max 1 (max A B)
  have he (x : E) (hx : ‖x‖ ≤ K) : x ∈ S := mem_closedBall_zero_iff.mpr hx
  have ha (x : E) (hx : x ∈ S) : ‖fderiv ℝ f x‖ ≤ L :=
    (hA x hx).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hb (x : E) (hx : x ∈ S) : ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ L :=
    (hB x hx).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨L,le_max_left _ _,fun x hx => ha x (he x hx),?_,?_⟩
  · intro x y hx hy
    exact hv.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hf.differentiable (by simp) z) ha (he y hy) (he x hx)
  · intro x y hx hy
    exact hv.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hd.differentiable le_rfl z) hb (he y hy) (he x hx)

theorem PairDifferential.compare (h : PairDifferential f K L) {x y : E}
    (hx : ‖x‖ ≤ K) (hy : ‖y‖ ≤ K) (u v : E) :
    ‖fderiv ℝ f x u-fderiv ℝ f y v‖ ≤ L*(‖u-v‖+‖x-y‖*‖v‖) := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (fderiv ℝ f x v) _).trans ?_
  rw [← map_sub,← ContinuousLinearMap.sub_apply,mul_add,← mul_assoc]
  exact add_le_add ((fderiv ℝ f x).le_of_opNorm_le (h.bound x hx) _)
    ((fderiv ℝ f x-fderiv ℝ f y).le_of_opNorm_le (h.slope x y hx hy) _)

end Critical.Shield
