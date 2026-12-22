import Critical.RollingTest

/-! Scale increments have a spatial Lipschitz bound proportional to
the change of scale. This follows by controlling the mixed second
derivative on the compact support of all dilations. -/
noncomputable section
namespace Critical.Shield.RollingNoise
open PAM4D FixedMass MeasureTheory Set Topology Filter
open scoped FixedMass NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 420000

variable (φ : UnitTorusMollifier) {a : ℝ} (ha : 0 < a)

include ha in
theorem mixed_dilation : ∃ K : ℝ, 0 ≤ K ∧ ∀ (u v : Range a) (x y : Coordinates 4),
    let f := fun z => realMollifierDilation4 u φ.φ z - realMollifierDilation4 v φ.φ z
    dist (f x) (f y) ≤ K * dist u v * dist x y := by
  let F : ℝ × Coordinates 4 → ℝ := fun z => realMollifierDilation4 z.1 φ.φ z.2
  let U := {z : ℝ × Coordinates 4 | 0 < z.1}
  let D := Icc a (1:ℝ) ×ˢ Metric.closedBall (0:Coordinates 4) φ.radius
  have ho : IsOpen U := isOpen_lt continuous_const continuous_fst
  have h : ContDiffOn ℝ 2 F U := by
    have hc : ContDiff ℝ 2 φ.φ := φ.smooth.of_le (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞) ≤ ⊤))
    have h₁ : ContDiffOn ℝ 2 (fun z : ℝ × Coordinates 4 => z.1) U :=
      contDiff_fst.contDiffOn
    have h₂ : ∀ z ∈ U, (z.1:ℝ) ≠ 0 := fun _ hz => ne_of_gt hz
    exact ((h₁.pow 4).inv (fun z hz => pow_ne_zero _ (h₂ z hz))).mul
      (hc.comp_contDiffOn ((h₁.inv h₂).smul contDiff_snd.contDiffOn))
  have hs : D ⊆ U := fun _ h => ha.trans_le h.1.1
  have ht : IsCompact D := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hf : ContDiffOn ℝ 1 (fderiv ℝ F) U :=
    h.fderiv_of_isOpen ho (by norm_num)
  obtain ⟨K,hK⟩ := ht.exists_bound_of_continuousOn
    ((hf.continuousOn_fderiv_of_isOpen ho le_rfl).mono hs)
  have hc : Convex ℝ D := (convex_Icc _ _).prod (convex_closedBall _ _)
  let A := ContinuousLinearMap.inr ℝ ℝ (Coordinates 4)
  refine ⟨max K 0*‖A‖,by positivity,?_⟩
  intro u v x y
  let f (z : Coordinates 4) := F (u,z) - F (v,z)
  have hd (w : Range a) (z : Coordinates 4) :
      HasFDerivAt (fun z => F (w,z)) ((fderiv ℝ F (w,z)).comp A) z := by
    have hu : ((w:ℝ),z) ∈ U := ha.trans_le w.property.1
    have hn := (h.differentiableOn (by norm_num) _ hu).differentiableAt (ho.mem_nhds hu)
    exact hn.hasFDerivAt.comp z (hasFDerivAt_prodMk_right (w:ℝ) z)
  have hg (z : Coordinates 4) : ‖fderiv ℝ f z‖ ≤ max K 0*‖A‖*dist u v := by
    by_cases hz : φ.radius < ‖z‖
    · have h₀ : f =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hz)] with z' hz'
        exact (sub_eq_zero.mpr ((outside φ ha u z' hz').trans (outside φ ha v z' hz').symm))
      rw [h₀.fderiv_eq,fderiv_const_apply,norm_zero]
      positivity
    have hz' : z ∈ Metric.closedBall (0:Coordinates 4) φ.radius :=
      Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact le_of_not_gt hz)
    have hh := hc.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hf.differentiableOn le_rfl z (hs hz)).differentiableAt
        (ho.mem_nhds (hs hz))) hK (show ((v:ℝ),z) ∈ D from ⟨v.property,hz'⟩)
          (show ((u:ℝ),z) ∈ D from ⟨u.property,hz'⟩)
    rw [← dist_eq_norm ((u:ℝ),z),Prod.dist_eq,dist_self,max_eq_left dist_nonneg] at hh
    rw [show fderiv ℝ f z = _ from ((hd u z).sub (hd v z)).fderiv,
      ← ContinuousLinearMap.sub_comp,mul_right_comm (max K 0)]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right
      (hh.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)) (norm_nonneg _))
  change dist (f x) (f y) ≤ _
  rw [dist_eq_norm,dist_eq_norm x]
  exact (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => ((hd u z).sub (hd v z)).differentiableAt)
    (fun z _ => hg z) (mem_univ y) (mem_univ x)

end Critical.Shield.RollingNoise
