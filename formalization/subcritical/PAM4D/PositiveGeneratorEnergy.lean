import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Energy estimate for strong trajectories on a positive
Hilbert-space generator domain. -/

open Set
open scoped InnerProductSpace Topology

noncomputable section

namespace PAM4D

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Positivity of the generator controls a strong trajectory by its
initial Hilbert norm. -/
theorem positiveGenerator_trajectory_norm_le {D : Submodule ℂ H} (A : D →ₗ[ℂ] H)
    (hA : ∀ u : D, 0 ≤ (⟪(u : H), A u⟫_ℂ).re)
    (u : ℝ → D) {T : ℝ} (hT : 0 ≤ T)
    (hCont : ContinuousOn (fun s => (u s : H)) (Icc 0 T))
    (hFlow : ∀ s ∈ Ioo (0 : ℝ) T, HasDerivAt (fun v => (u v : H)) (-A (u s)) s) :
    ‖(u T : H)‖ ≤ ‖(u 0 : H)‖ := by
  letI : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
  let F (s : ℝ) := ‖(u s : H)‖ ^ 2
  have hD (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) T) :
      HasDerivAt F (-2 * (⟪(u s : H), A (u s)⟫_ℂ).re) s := by
    have h := (hFlow s hs).norm_sq
    change HasDerivAt F (2 * (⟪(u s : H), -A (u s)⟫_ℂ).re) s at h
    simpa only [inner_neg_right, Complex.neg_re, mul_neg, neg_mul] using h
  have hF : AntitoneOn F (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T) (hCont.norm.pow 2)
    · rw [interior_Icc]
      exact fun s hs => (hD s hs).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      rw [(hD s hs).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (hA (u s))
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hF ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT)

end PAM4D
