import FixedMass.RareCorrectionReality
import FixedMass.RareCorrectionOrder

/-! Conversion from physical complex torus pairings to the real
centered pairings used in the Rayleigh weak limit. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

set_option maxHeartbeats 850000
set_option maxRecDepth 3000
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

def rareCenteredComplexRestriction (L : ℝ) [Fact (0 < L)] (f : EuclideanRealL2) :
    PhysicalTorusL2 L :=
  rareTorusComplexify L (rareCenteredTorusRestriction L f)

theorem rareCenteredRealize_inner_eq_restriction {L : ℝ} [Fact (0 < L)] (A : PhysicalTorusOperator L)
    (f g : EuclideanRealL2) :
    ⟪f,rareCenteredRealize A g⟫_ℝ =
      (⟪rareCenteredComplexRestriction L f,A (rareCenteredComplexRestriction L g)⟫_ℂ).re := by
  change ⟪f,centeredTorusOperator (rareRealOperator A) g⟫_ℝ = _
  rw [centeredTorusOperator_inner,← rareCenteredTorusRestriction_eq_adjoint L,
    ← rareCenteredTorusRestriction_eq_adjoint L,rareRealOperator_inner_eq_re]
  rfl

theorem rareCenteredComplexRestriction_correction {L m t : ℝ} [Fact (0 < L)] (hm : 0 < m) (ht : 0 < t)
    (f : EuclideanRealL2) :
    rareCenteredComplexRestriction L (rareCenteredRealize (rareTorusCorrection L m t hm ht) f) =
      rareTorusCorrection L m t hm ht (rareCenteredComplexRestriction L f) := by
  let E := (centeredTorusL2Embedding L).toContinuousLinearMap
  let C := rareTorusCorrection L m t hm ht
  have hE : E.adjoint ∘L E = 1 := E.norm_map_iff_adjoint_comp_self.mp
    (centeredTorusL2Embedding L).norm_map
  rw [rareCenteredComplexRestriction,rareCenteredComplexRestriction,
    rareCenteredTorusRestriction_eq_adjoint L,rareCenteredTorusRestriction_eq_adjoint L]
  change rareTorusComplexify L (E.adjoint (E (rareRealOperator C (E.adjoint f)))) =
    C (rareTorusComplexify L (E.adjoint f))
  rw [← ContinuousLinearMap.comp_apply E.adjoint E,hE,ContinuousLinearMap.one_apply]
  exact (rareTorusCorrection_complexify hm ht (E.adjoint f)).symm

theorem rareCenteredRealize_inner_eq_restriction_left {L : ℝ} [Fact (0 < L)]
    (f : EuclideanRealL2) (g : TorusRealL2 L) :
    ⟪f,centeredTorusL2Embedding L g⟫_ℝ =
      (⟪rareCenteredComplexRestriction L f,rareTorusComplexify L g⟫_ℂ).re := by
  let E := (centeredTorusL2Embedding L).toContinuousLinearMap
  let r := rareCenteredTorusRestriction L f
  have hE : ⟪f,centeredTorusL2Embedding L g⟫_ℝ = ⟪r,g⟫_ℝ := by
    change ⟪f,E g⟫_ℝ = ⟪rareCenteredTorusRestriction L f,g⟫_ℝ
    rw [rareCenteredTorusRestriction_eq_adjoint]
    exact (E.adjoint_inner_left g f).symm
  rw [hE]
  have h := rareRealOperator_inner_eq_re (L := L) 1 r g
  simpa only [rareRealOperator_one,ContinuousLinearMap.one_apply] using h

theorem tendsto_rareWeakOperator_moving_inner
    (A : ℕ → EuclideanRealL2 →L[ℝ] EuclideanRealL2) (R : EuclideanRealL2 →L[ℝ] EuclideanRealL2)
    {B : ℝ} (hBound : ∀ᶠ n in atTop, ‖A n‖ ≤ B)
    (hWeak : ∀ x y, Tendsto (fun n => ⟪x,A n y⟫_ℝ) atTop (𝓝 ⟪x,R y⟫_ℝ))
    (x y : ℕ → EuclideanRealL2) (x₀ y₀ : EuclideanRealL2)
    (hx : Tendsto x atTop (𝓝 x₀)) (hy : Tendsto y atTop (𝓝 y₀)) :
    Tendsto (fun n => ⟪x n,A n (y n)⟫_ℝ) atTop (𝓝 ⟪x₀,R y₀⟫_ℝ) := by
  have hX : Tendsto (fun n => ‖x n-x₀‖) atTop (𝓝 0) := by
    simpa only [dist_eq_norm] using (tendsto_iff_dist_tendsto_zero.mp hx)
  have hY : Tendsto (fun n => ‖y n-y₀‖) atTop (𝓝 0) := by
    simpa only [dist_eq_norm] using (tendsto_iff_dist_tendsto_zero.mp hy)
  have hSum : Tendsto (fun n => B*(‖x n-x₀‖*‖y n‖+‖x₀‖*‖y n-y₀‖)) atTop (𝓝 0) := by
    simpa only [zero_mul,mul_zero,add_zero] using ((hX.mul hy.norm).add (hY.const_mul ‖x₀‖)).const_mul B
  refine (hWeak x₀ y₀).congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hSum)
  filter_upwards [hBound] with n hn
  rw [dist_comm,dist_eq_norm,show ⟪x n,A n (y n)⟫_ℝ - ⟪x₀,A n y₀⟫_ℝ =
      ⟪x n-x₀,A n (y n)⟫_ℝ + ⟪x₀,A n (y n-y₀)⟫_ℝ by
    rw [inner_sub_left,map_sub,inner_sub_right]
    ring]
  have hN (g : EuclideanRealL2) : ‖A n g‖ ≤ B*‖g‖ :=
    ((A n).le_opNorm _).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
  calc
    _ ≤ ‖⟪x n-x₀,A n (y n)⟫_ℝ‖+‖⟪x₀,A n (y n-y₀)⟫_ℝ‖ := norm_add_le _ _
    _ ≤ ‖x n-x₀‖*(B*‖y n‖)+‖x₀‖*(B*‖y n-y₀‖) :=
      add_le_add ((norm_inner_le_norm (𝕜 := ℝ) _ _).trans (mul_le_mul_of_nonneg_left (hN _) (norm_nonneg _)))
        ((norm_inner_le_norm (𝕜 := ℝ) _ _).trans (mul_le_mul_of_nonneg_left (hN _) (norm_nonneg _)))
    _ = _ := by ring

theorem tendsto_rareWeakStrong_inner
    (u v : ℕ → EuclideanRealL2) (u₀ v₀ : EuclideanRealL2) {B : ℝ}
    (hBound : ∀ n, ‖u n‖ ≤ B)
    (hWeak : ∀ q, Tendsto (fun n => ⟪q,u n⟫_ℝ) atTop (𝓝 ⟪q,u₀⟫_ℝ))
    (hStrong : Tendsto v atTop (𝓝 v₀)) :
    Tendsto (fun n => ⟪u n,v n⟫_ℝ) atTop (𝓝 ⟪u₀,v₀⟫_ℝ) := by
  have hDist : Tendsto (fun n => B*‖v n-v₀‖) atTop (𝓝 0) := by
    simpa only [dist_eq_norm,mul_zero] using (tendsto_iff_dist_tendsto_zero.mp hStrong).const_mul B
  have hTest : Tendsto (fun n => ⟪u n,v₀⟫_ℝ) atTop (𝓝 ⟪u₀,v₀⟫_ℝ) := by
    simpa only [real_inner_comm v₀] using hWeak v₀
  refine hTest.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) (.of_forall fun n => ?_) hDist)
  rw [dist_comm,dist_eq_norm,← inner_sub_right]
  exact (norm_inner_le_norm (𝕜 := ℝ) _ _).trans (mul_le_mul_of_nonneg_right (hBound n) (norm_nonneg _))

theorem rareCenteredComplexRestriction_sub {L : ℝ} [Fact (0 < L)] (f g : EuclideanRealL2) :
    rareCenteredComplexRestriction L (f-g) =
      rareCenteredComplexRestriction L f - rareCenteredComplexRestriction L g := by
  simp only [rareCenteredComplexRestriction,rareCenteredTorusRestriction_eq_adjoint,map_sub]

theorem rareCenteredComplexRestriction_norm_eq {L : ℝ} [Fact (0 < L)] (f : EuclideanRealL2)
    (hf : centeredTorusL2Embedding L (rareCenteredTorusRestriction L f) = f) :
    ‖rareCenteredComplexRestriction L f‖ = ‖f‖ := by
  rw [rareCenteredComplexRestriction,rareTorusComplexify_norm]
  calc
    _ = ‖centeredTorusL2Embedding L (rareCenteredTorusRestriction L f)‖ :=
      ((centeredTorusL2Embedding L).norm_map _).symm
    _ = _ := congrArg norm hf

theorem rareCenteredComplexRestriction_inner_of_centered {L : ℝ} [Fact (0 < L)] {f : EuclideanRealL2}
    (hf : centeredTorusL2Embedding L (rareCenteredTorusRestriction L f) = f) (g : EuclideanRealL2) :
    (⟪rareCenteredComplexRestriction L f,rareCenteredComplexRestriction L g⟫_ℂ).re = ⟪f,g⟫_ℝ := by
  have h := rareCenteredRealize_inner_eq_restriction_left g (rareCenteredTorusRestriction L f)
  rw [hf,real_inner_comm f g] at h
  rw [← Complex.conj_re,← inner_conj_symm]
  exact h.symm

theorem tendsto_rareRayleigh_leading_terms
    (A C D : ℕ → EuclideanRealL2 →L[ℝ] EuclideanRealL2)
    (A₀ C₀ D₀ : EuclideanRealL2 →L[ℝ] EuclideanRealL2)
    (u φ : ℕ → EuclideanRealL2) (u₀ φ₀ : EuclideanRealL2) {B BR : ℝ}
    (hU : ∀ n, ‖u n‖ ≤ B) (hA : ∀ᶠ n in atTop, ‖A n‖ ≤ BR)
    (hUWeak : ∀ q, Tendsto (fun n => ⟪q,u n⟫_ℝ) atTop (𝓝 ⟪q,u₀⟫_ℝ))
    (hAWeak : ∀ x y, Tendsto (fun n => ⟪x,A n y⟫_ℝ) atTop (𝓝 ⟪x,A₀ y⟫_ℝ))
    (hC : Tendsto (fun n => C n (u n)) atTop (𝓝 (C₀ u₀)))
    (hD : Tendsto (fun n => D n (u n)) atTop (𝓝 (D₀ u₀)))
    (hφ : Tendsto φ atTop (𝓝 φ₀)) :
    Tendsto (fun n => 2*⟪u n,φ n⟫_ℝ - ⟪φ n,A n (φ n)⟫_ℝ - ⟪u n,(C n-D n) (u n)⟫_ℝ)
      atTop (𝓝 (2*⟪u₀,φ₀⟫_ℝ - ⟪φ₀,A₀ φ₀⟫_ℝ - ⟪u₀,(C₀-D₀) u₀⟫_ℝ)) := by
  exact (((tendsto_rareWeakStrong_inner u φ u₀ φ₀ hU hUWeak hφ).const_mul 2).sub
    (tendsto_rareWeakOperator_moving_inner A A₀ hA hAWeak φ φ φ₀ φ₀ hφ hφ)).sub
    (tendsto_rareWeakStrong_inner u (fun n => C n (u n)-D n (u n)) u₀
      (C₀ u₀-D₀ u₀) hU hUWeak (hC.sub hD))

end FixedMass
