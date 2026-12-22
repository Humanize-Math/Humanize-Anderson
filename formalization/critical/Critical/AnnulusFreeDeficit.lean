import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Exact two-sided expansion of the non-free Green error.
The positive insertion acts once more on the tangent column. This
retains the spatial support where the screening mechanism was active. -/
noncomputable section
namespace Critical.Tangent.GreenSum
open scoped InnerProductSpace
set_option maxHeartbeats 320000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (H X T : E →L[ℂ] E) {l r u v p q g h : E}

theorem split (hs : ∀ i j, ⟪H i,j⟫_ℂ = ⟪i,H j⟫_ℂ)
    (hx : ∀ i j, ⟪X i,j⟫_ℂ = ⟪i,X j⟫_ℂ)
    (hl : H u = l + X g) (hr : H p = r + X h) :
    ⟪l,T r⟫_ℂ - ⟪H v,T (H q)⟫_ℂ =
      ⟪u-v,H (T (H p))⟫_ℂ + ⟪H (T.adjoint (H v)),p-q⟫_ℂ -
      ⟪g,X (T r)⟫_ℂ - ⟪X (T.adjoint (H u)),h⟫_ℂ := by
  rw [← hs (u-v),map_sub,inner_sub_left,hs (T.adjoint _),
    ContinuousLinearMap.adjoint_inner_left,map_sub,map_sub,inner_sub_right,
    ← hx g, hx (T.adjoint _),ContinuousLinearMap.adjoint_inner_left,
    hr,map_add,inner_add_right,hl]
  simp only [inner_add_left,inner_add_right]
  abel

theorem estimate (hs : ∀ i j, ⟪H i,j⟫_ℂ = ⟪i,H j⟫_ℂ)
    (hx : ∀ i j, ⟪X i,j⟫_ℂ = ⟪i,X j⟫_ℂ)
    (hl : H u = l + X g) (hr : H p = r + X h)
    {K R a c t : ℝ} (ht : 0 ≤ t) (hk : ‖g‖ ≤ K) (hk' : ‖h‖ ≤ K)
    (ha : ‖u-v‖ ≤ 4*R*a) (hc : ‖p-q‖ ≤ 4*R*c) :
    t^3 * ‖⟪l,T r⟫_ℂ - ⟪H v,T (H q)⟫_ℂ‖ ≤
      4*R*((t*a)*(t^2*‖H (T (H p))‖) + (t*c)*(t^2*‖H (T.adjoint (H v))‖)) +
      K*(t^3*‖X (T r)‖ + t^3*‖X (T.adjoint (H u))‖) := by
  rw [split H X T hs hx hl hr]
  refine le_trans (mul_le_mul_of_nonneg_left (le_trans (norm_sub_le _ _)
    (add_le_add (le_trans (norm_sub_le _ _)
      (add_le_add (norm_add_le _ _) (norm_inner_le_norm _ _)))
      (norm_inner_le_norm _ _))) (by positivity)) ?_
  refine le_trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (add_le_add
      ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _)))
      ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hc (norm_nonneg _))))
      (mul_le_mul_of_nonneg_right hk (norm_nonneg _)))
      (mul_le_mul_of_nonneg_left hk' (norm_nonneg _))) (by positivity)) ?_
  exact le_of_eq (by ring)

end Critical.Tangent.GreenSum
