import FixedMass.RareWeakGradientClosure

/-! Weighted Cauchy–Schwarz for the positive Euclidean mollifier. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

set_option maxHeartbeats 450000

theorem rare_integral_weighted_sq_le
    (u w : Coordinates 4 → ℝ) (hu : AEStronglyMeasurable u volume) (hw : Integrable w)
    (hw₀ : ∀ᵐ x ∂(volume : Measure (Coordinates 4)), 0 ≤ w x)
    (hu₂ : Integrable (fun x => (u x)^2*w x)) :
    (∫ x,u x*w x)^2 ≤ (∫ x,w x)*(∫ x,(u x)^2*w x) := by
  let g (x : Coordinates 4) := Real.sqrt (w x)
  let f (x : Coordinates 4) := u x*g x
  have hg : AEStronglyMeasurable g volume := Real.continuous_sqrt.comp_aestronglyMeasurable
    hw.aestronglyMeasurable
  have hg₂ : (fun x => (g x)^2) =ᵐ[(volume : Measure (Coordinates 4))] w := hw₀.mono fun x hx =>
    Real.sq_sqrt hx
  have hf₂ : (fun x => (f x)^2) =ᵐ[(volume : Measure (Coordinates 4))]
      fun x => (u x)^2*w x := hg₂.mono fun x hx => by
    change (g x)^2 = w x at hx
    change (u x*g x)^2 = (u x)^2*w x
    rw [mul_pow,hx]
  have hgLp : MemLp g 2 volume := (memLp_two_iff_integrable_sq hg).mpr (hw.congr hg₂.symm)
  have hfLp : MemLp f 2 volume := (memLp_two_iff_integrable_sq (hu.mul hg)).mpr (hu₂.congr hf₂.symm)
  let G : EuclideanRealL2 := hgLp.toLp g
  let F : EuclideanRealL2 := hfLp.toLp f
  have hG : ‖G‖^2 = ∫ x,w x := by
    rw [← rareL2_integral_sq]
    apply integral_congr_ae
    filter_upwards [hgLp.coeFn_toLp,hg₂] with x hx h'
    change (g x)^2 = w x at h'
    change (G x)^2 = _
    rw [hx,h']
  have hF : ‖F‖^2 = ∫ x,(u x)^2*w x := by
    rw [← rareL2_integral_sq]
    apply integral_congr_ae
    filter_upwards [hfLp.coeFn_toLp,hf₂] with x hx h'
    change (f x)^2 = (u x)^2*w x at h'
    change (F x)^2 = _
    rw [hx,h']
  have hPair : (∫ x,u x*w x) = ⟪G,F⟫_ℝ := by
    rw [← rareL2_test_pairing F hgLp]
    apply integral_congr_ae
    filter_upwards [hfLp.coeFn_toLp,hg₂] with x hx hy
    change (g x)^2 = w x at hy
    change u x*w x = F x*g x
    rw [hx]
    change u x*w x = (u x*g x)*g x
    rw [mul_assoc,← pow_two,hy]
  have h := pow_le_pow_left₀ (norm_nonneg ⟪G,F⟫_ℝ) (norm_inner_le_norm (𝕜 := ℝ) G F) 2
  rw [← hPair,Real.norm_eq_abs,sq_abs,mul_pow,hG,hF] at h
  exact h

end FixedMass
