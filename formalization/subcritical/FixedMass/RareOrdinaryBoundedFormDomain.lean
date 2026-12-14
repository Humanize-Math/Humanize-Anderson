import FixedMass.RareOrdinaryWeakSource
import FixedMass.RareBesselL4Source
import FixedMass.RareBesselDuality

/-! A bounded ordinary limiting profile gives the form domain directly
from its weak equation. -/

open Filter MeasureTheory PAM4D Set
open scoped ENNReal InnerProductSpace FixedMass Topology

noncomputable section
namespace FixedMass

theorem memLp_four_of_weak_negativeLaplacian_two
    (hTalenti : TalentiSharpSobolev4) (u F : EuclideanRealL2)
    (hEq : hasWeakNegativeLaplacian4 u F) : MemLp (⇑u) 4 volume := by
  let z : Coordinates 4 → ℝ := 0
  have hz : MemLp z 2 volume := MemLp.zero
  have hB := rareKatoBessel_order_of_weakEquation u F z z (μ := 0) hz le_rfl
    (.of_forall fun _ ↦ le_rfl) (by simp [z])
    (by simpa only [rareFormFirstSource,z,Pi.zero_apply,mul_zero,zero_mul,sub_zero,add_zero] using hEq)
  have hF : MemLp (fun x ↦ |F x|+|u x|) 2 volume := by
    simpa only [Real.norm_eq_abs,Pi.add_apply] using (Lp.memLp F).norm.add (Lp.memLp u).norm
  have hL4 := rareBesselConvolution_memLp_four_of_two hTalenti hF
  refine hL4.mono' (Lp.memLp u).aestronglyMeasurable ?_
  simpa only [Real.norm_eq_abs,z,Pi.zero_apply,abs_zero,zero_mul,rareBesselConvolution,mul_zero,integral_zero,
    add_zero] using hB

private theorem rareOrdinary_boundedProfile_product_memLp
    (h u : EuclideanRealL2) {B : ℝ}
    (hb : ∀ᵐ x ∂(volume : Measure (Coordinates 4)), |h x| ≤ B) :
    MemLp (fun x ↦ h x*u x) 2 volume := by
  refine ((Lp.memLp u).norm.const_mul B).mono'
    ((Lp.memLp h).aestronglyMeasurable.mul (Lp.memLp u).aestronglyMeasurable) ?_
  filter_upwards [hb] with x hx
  simpa only [norm_mul,Real.norm_eq_abs] using mul_le_mul_of_nonneg_right hx (abs_nonneg (u x))

set_option maxHeartbeats 2600000 in
theorem rareOrdinary_form_domain_of_bounded_weak_equations
    (hTalenti : TalentiSharpSobolev4) (R Q : EuclideanRealL2 →L[ℝ] EuclideanRealL2)
    (h : EuclideanRealL2) {B : ℝ}
    (hb : ∀ᵐ x ∂(volume : Measure (Coordinates 4)), |h x| ≤ B)
    (hEq : ∀ f k : RareWeakPDETest,
      ⟪k.negativeLaplacianAsLp,R f.asLp⟫_ℝ+⟪k.asLp,Q (R f.asLp)⟫_ℝ -
        (∫ x,h x*k.value x*R f.asLp x) = ⟪k.asLp,f.asLp⟫_ℝ) :
    ∀ f : EuclideanRealL2, MemLp (⇑(R f)) 4 volume := by
  have hAll := rareOrdinary_weak_tests_of_all_sources R Q h hEq
  intro f
  let u := R f
  let p := rareOrdinary_boundedProfile_product_memLp h u hb
  let H := p.toLp (fun x ↦ h x*u x)
  let F := f+H-Q u
  refine memLp_four_of_weak_negativeLaplacian_two hTalenti u F ?_
  intro k
  have hK : ⇑k.asLp =ᵐ[volume] k.value := MemLp.coeFn_toLp _
  have hKΔ : ⇑k.negativeLaplacianAsLp =ᵐ[volume] k.negativeLaplacian := MemLp.coeFn_toLp _
  have hH : ⇑H =ᵐ[volume] (fun x ↦ h x*u x) := p.coeFn_toLp
  have hL : ⟪k.negativeLaplacianAsLp,u⟫_ℝ = ∫ x,u x*k.negativeLaplacian x := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hKΔ] with x hx
    change u x*k.negativeLaplacianAsLp x = _
    rw [hx]
  have hF : ⟪k.asLp,F⟫_ℝ = ∫ x,F x*k.value x := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hK] with x hx
    change F x*k.asLp x = _
    rw [hx]
  have hPair : ⟪k.asLp,H⟫_ℝ = ∫ x,h x*k.value x*u x := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hK,hH] with x h₁ h₂
    change H x*k.asLp x = _
    rw [h₁,h₂]
    ring
  have hu : ⟪k.negativeLaplacianAsLp,u⟫_ℝ + ⟪k.asLp,Q u⟫_ℝ - ⟪k.asLp,H⟫_ℝ = ⟪k.asLp,f⟫_ℝ := by
    rw [hPair]
    exact hAll f k
  rw [← hL,← hF]
  simp only [F,inner_add_right,inner_sub_right]
  linarith only [hu]

end FixedMass
