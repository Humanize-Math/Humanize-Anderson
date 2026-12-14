import FixedMass.ShootingPath

/-! Local return estimates for the ordinary and inserted pieces of the
counterterm shooting path. -/

open Function Set
open scoped Topology

noncomputable section
namespace FixedMass

theorem signed_mean_retreat_nonpos_of_scaled_drift
    {f : ℝ → ℝ} {a b h K σ speed : ℝ} (hab : a ≤ b) (hspeed : 0 ≤ speed)
    (hK : K ≤ h) (hσ : σ = 1 ∨ σ = -1) (hf : ContinuousOn f (Icc a b))
    (hDifferentiable : ∀ t ∈ Ioo a b, DifferentiableAt ℝ f t)
    (hDrift : ∀ t ∈ Ioo a b, |deriv f t-2*speed*f t| ≤ speed*K)
    (hBand : ∀ t ∈ Icc a b, h/2 ≤ σ*f t) : σ*f a-σ*f b ≤ 0 := by
  let g (t : ℝ) := σ*f t
  have hg (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt g (σ*deriv f t) t :=
    (hDifferentiable t ht).hasDerivAt.const_mul σ
  have hMono : MonotoneOn g (Icc a b) := monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (continuousOn_const.mul hf) (fun t ht ↦ by
      rw [interior_Icc] at ht
      exact (hg t ht).differentiableAt.differentiableWithinAt) (by
      intro t ht
      rw [interior_Icc] at ht
      rw [(hg t ht).deriv]
      have h := hBand t ⟨ht.1.le,ht.2.le⟩
      have hE := abs_le.mp (hDrift t ht)
      have hh := mul_le_mul_of_nonneg_left h hspeed
      have hK' := mul_le_mul_of_nonneg_left hK hspeed
      rcases hσ with rfl | rfl <;> simp only [one_mul,neg_one_mul] at h hh ⊢ <;> nlinarith only [hE.1,hE.2,hh,hK'])
  exact sub_nonpos.mpr (hMono ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩ hab)

theorem signed_mean_retreat_le_of_derivative_bound
    {f : ℝ → ℝ} {a b D σ : ℝ} (hab : a ≤ b) (hD : 0 ≤ D)
    (hσ : σ = 1 ∨ σ = -1) (hf : ContinuousOn f (Icc a b))
    (hDifferentiable : ∀ t ∈ Ioo a b, DifferentiableAt ℝ f t)
    (hDeriv : ∀ t ∈ Ioo a b, |deriv f t| ≤ D) :
    σ*f a-σ*f b ≤ D*(b-a) := by
  let g (t : ℝ) := σ*f t+D*t
  have hg (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt g (σ*deriv f t+D) t := by
    exact ((hDifferentiable t ht).hasDerivAt.const_mul σ).add (by
      simpa only [mul_one] using (hasDerivAt_id t).const_mul D)
  have hc : ContinuousOn g (Icc a b) :=
    (continuousOn_const.mul hf).add ((continuous_const.mul continuous_id).continuousOn)
  have hMono : MonotoneOn g (Icc a b) := monotoneOn_of_deriv_nonneg (convex_Icc a b) hc (fun t ht ↦ by
    rw [interior_Icc] at ht
    exact (hg t ht).differentiableAt.differentiableWithinAt) (by
      intro t ht
      rw [interior_Icc] at ht
      rw [(hg t ht).deriv]
      have h := abs_le.mp (hDeriv t ht)
      rcases hσ with rfl | rfl <;> simp only [one_mul,neg_one_mul] <;> linarith only [h.1,h.2])
  have h := hMono ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩ hab
  dsimp only [g] at h
  linarith only [h,show D*(b-a) = D*b-D*a by ring]

end FixedMass
