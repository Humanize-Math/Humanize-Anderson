import FixedMass.PhysicalInverseLocalAnalytic
import FixedMass.QuadraticTightnessBoundary

/-! The exact contour identity for a difference of two physical local
Gaussian phases after the discrete activation decisions are fixed. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal FixedMass InnerProductSpace NNReal Topology

noncomputable section
namespace FixedMass

local instance physicalInverseLocalGaussianContour_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem norm_localGaussianPhase_sub_le_two {J : Type*} (m : ℝ) (hm : 0 < m)
    (V V' D : UnitTorusOperator) (hV : ∀ u v, ⟪V u,v⟫_ℂ = ⟪u,V v⟫_ℂ)
    (hV' : ∀ u v, ⟪V' u,v⟫_ℂ = ⟪u,V' v⟫_ℂ)
    (hD : ∀ u v, ⟪D u,v⟫_ℂ = ⟪u,D v⟫_ℂ) {σ η g : ℝ} (hσ : 0 < σ) (hη : 0 ≤ η)
    (hg : 0 < g) (s : Finset J) (f : J → UnitTorusL2) {z : ℂ} (hz : 0 ≤ z.im) :
    ‖localGaussianPhase m hm V' D σ η g s f z - localGaussianPhase m hm V D σ η g s f z‖ ≤ 2 :=
  (norm_sub_le _ _).trans ((add_le_add
    (norm_localGaussianPhase_le_one m hm V' D hV' hD hσ hη hg s f hz)
    (norm_localGaussianPhase_le_one m hm V D hV hD hσ hη hg s f hz)).trans_eq (by norm_num))

set_option maxHeartbeats 1300000 in
theorem gaussian_vertical_weight_identity_of_localGaussianPhase_sub
    {J : Type*} (m : ℝ) (hm : 0 < m) (V V' D : UnitTorusOperator)
    (hV : ∀ u v, ⟪V u,v⟫_ℂ = ⟪u,V v⟫_ℂ) (hV' : ∀ u v, ⟪V' u,v⟫_ℂ = ⟪u,V' v⟫_ℂ)
    (hD : ∀ u v, ⟪D u,v⟫_ℂ = ⟪u,D v⟫_ℂ)
    {σ η g : ℝ} (hσ : 0 < σ) (hη : 0 ≤ η) (hg : 0 < g) (s : Finset J) (f : J → UnitTorusL2)
    (w w' : ℝ → ℂ) (hw : Continuous w) (hw' : ∀ᵐ t : ℝ, HasDerivAt w (w' t) t)
    (hwi : Integrable w) (hw'i : Integrable w')
    (hwTop : Tendsto w atTop (𝓝 0)) (hwBot : Tendsto w atBot (𝓝 0)) :
    let Δ (z : ℂ) := localGaussianPhase m hm V' D σ η g s f z - localGaussianPhase m hm V D σ η g s f z
    (∀ y : ℝ, 0 < y → ∀ a b : ℝ, ∃ K : ℝ≥0,
      LipschitzOnWith K (fun t ↦ w t * ((2 : ℂ)⁻¹*Δ ((t : ℂ) + (y : ℂ)*Complex.I))) (Icc a b)) →
    (∫ t, w t * Δ (t : ℂ)) = (∫ t, w t * Δ ((t : ℂ) + Complex.I)) +
      Complex.I * ∫ y in Ioc (0 : ℝ) 1, ∫ t, w' t * Δ ((t : ℂ) + (y : ℂ)*Complex.I) := by
  intro Δ hLip
  let F (z : ℂ) := (2 : ℂ)⁻¹*Δ z
  have hFAt (z : ℂ) (hz : 0 ≤ z.im) : DifferentiableAt ℂ F z :=
    ((differentiableAt_localGaussianPhase m hm V' D hV' hD hσ hη g s f hz).sub
      (differentiableAt_localGaussianPhase m hm V D hV hD hσ hη g s f hz)).const_mul _
  have hF : DifferentiableOn ℂ F {z : ℂ | 0 < z.im} :=
    fun z hz ↦ (hFAt z (le_of_lt (show 0 < z.im from hz))).differentiableWithinAt
  have hB (z : ℂ) (hz : 0 < z.im) : ‖F z‖ ≤ 1 := by
    have h := norm_localGaussianPhase_sub_le_two m hm V V' D hV hV' hD hσ hη hg s f hz.le
    change ‖(2 : ℂ)⁻¹*Δ z‖ ≤ _
    rw [norm_mul,norm_inv,Complex.norm_two]
    exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans_eq (by norm_num)
  have hBoundary (t : ℝ) :
      Tendsto (fun u : ℝ ↦ F ((t : ℂ) + (u : ℂ)*Complex.I)) (𝓝[>] (0 : ℝ)) (𝓝 (F (t : ℂ))) := by
    have hLine : Continuous (fun u : ℝ ↦ (t : ℂ) + (u : ℂ)*Complex.I) := by fun_prop
    have hLineT : Tendsto (fun u : ℝ ↦ (t : ℂ) + (u : ℂ)*Complex.I)
        (𝓝[>] (0 : ℝ)) (𝓝 (t : ℂ)) := by
      simpa only [Complex.ofReal_zero,zero_mul,add_zero] using
        (hLine.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ))
    exact (hFAt (t : ℂ) (by simp)).continuousAt.tendsto.comp hLineT
  have h := gaussian_vertical_weight_identity_of_bounded_analytic w w' F hw hw' hwi hw'i hwTop hwBot
    hF hB hLip (ae_of_all _ hBoundary)
  have hScale (a z : ℂ) : a*F z = (2 : ℂ)⁻¹*(a*Δ z) := by dsimp only [F]; ring
  simp_rw [hScale,integral_const_mul] at h
  linear_combination 2*h

theorem gaussian_vertical_weight_identity_of_localGaussianPhase_sub_locLip
    {J : Type*} (m : ℝ) (hm : 0 < m) (V V' D : UnitTorusOperator)
    (hV : ∀ u v, ⟪V u,v⟫_ℂ = ⟪u,V v⟫_ℂ) (hV' : ∀ u v, ⟪V' u,v⟫_ℂ = ⟪u,V' v⟫_ℂ)
    (hD : ∀ u v, ⟪D u,v⟫_ℂ = ⟪u,D v⟫_ℂ)
    {σ η g : ℝ} (hσ : 0 < σ) (hη : 0 ≤ η) (hg : 0 < g) (s : Finset J) (f : J → UnitTorusL2)
    (w w' : ℝ → ℂ) (hw : Continuous w) (hw' : ∀ᵐ t : ℝ, HasDerivAt w (w' t) t)
    (hwi : Integrable w) (hw'i : Integrable w')
    (hwTop : Tendsto w atTop (𝓝 0)) (hwBot : Tendsto w atBot (𝓝 0))
    (hwLip : ∀ a b : ℝ, ∃ K : ℝ≥0, LipschitzOnWith K w (Icc a b)) :
    let Δ (z : ℂ) := localGaussianPhase m hm V' D σ η g s f z - localGaussianPhase m hm V D σ η g s f z
    (∫ t, w t * Δ (t : ℂ)) = (∫ t, w t * Δ ((t : ℂ) + Complex.I)) +
      Complex.I * ∫ y in Ioc (0 : ℝ) 1, ∫ t, w' t * Δ ((t : ℂ) + (y : ℂ)*Complex.I) := by
  intro Δ
  apply gaussian_vertical_weight_identity_of_localGaussianPhase_sub m hm V V' D hV hV' hD
    hσ hη hg s f w w' hw hw' hwi hw'i hwTop hwBot
  let F (z : ℂ) := (2 : ℂ)⁻¹*Δ z
  have hF : DifferentiableOn ℂ F {z : ℂ | 0 < z.im} := by
    intro z hz
    have hz' : 0 ≤ z.im := (show 0 < z.im from hz).le
    exact (((differentiableAt_localGaussianPhase m hm V' D hV' hD hσ hη g s f hz').sub
      (differentiableAt_localGaussianPhase m hm V D hV hD hσ hη g s f hz')).const_mul _).differentiableWithinAt
  have hB (z : ℂ) (hz : 0 < z.im) : ‖F z‖ ≤ 1 := by
    have h := norm_localGaussianPhase_sub_le_two m hm V V' D hV hV' hD hσ hη hg s f hz.le
    change ‖(2 : ℂ)⁻¹*Δ z‖ ≤ _
    rw [norm_mul,norm_inv,Complex.norm_two]
    exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans_eq (by norm_num)
  exact bounded_analytic_horizontal_mul_locally_lipschitz w F hwLip hF hB

end FixedMass
