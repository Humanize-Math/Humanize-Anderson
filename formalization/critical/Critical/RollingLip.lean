import Critical.RollingNet
import FixedMass.LocalizedGaussianCoordinate

/-! Scale derivatives of the mollifying kernel are bounded on each compact
range of positive scales, uniformly in the torus coordinates. -/
noncomputable section
namespace Critical.Shield.RollingNoise
open PAM4D FixedMass MeasureTheory Set Topology Filter
open scoped FixedMass NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 420000

variable (φ : UnitTorusMollifier) {a : ℝ} (ha : 0 < a)

def kernel (ε : ℝ) := torusRealMollifier 1 (realMollifierDilation4 ε φ.φ)

include ha

theorem outside (u : Range a) (x : Coordinates 4) (hx : φ.radius < ‖x‖) :
    realMollifierDilation4 u φ.φ x = 0 :=
  realMollifierDilation4_support (ha.trans_le u.property.1) φ.support _
    ((mul_le_of_le_one_left φ.radius_nonneg u.property.2).trans_lt hx)

theorem function_scale :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (u v : Range a) (x : Coordinates 4),
      ‖realMollifierDilation4 u φ.φ x - realMollifierDilation4 v φ.φ x‖ ≤ K * dist u v := by
  let F : ℝ × Coordinates 4 → ℝ := fun z => realMollifierDilation4 z.1 φ.φ z.2
  let U := {z : ℝ × Coordinates 4 | 0 < z.1}
  let D := Icc a (1:ℝ) ×ˢ Metric.closedBall (0:Coordinates 4) φ.radius
  have ho : IsOpen U := isOpen_lt continuous_const continuous_fst
  have h : ContDiffOn ℝ 1 F U := by
    have hc : ContDiff ℝ 1 φ.φ := φ.smooth.of_le (by simp)
    have h₁ : ContDiffOn ℝ 1 (fun z : ℝ × Coordinates 4 => z.1) U :=
      contDiff_fst.contDiffOn
    have h₂ : ∀ z ∈ U, (z.1:ℝ) ≠ 0 := fun _ hz => ne_of_gt hz
    exact ((h₁.pow 4).inv (fun z hz => pow_ne_zero _ (h₂ z hz))).mul
      (hc.comp_contDiffOn ((h₁.inv h₂).smul contDiff_snd.contDiffOn))
  have hs : D ⊆ U := fun _ h => ha.trans_le h.1.1
  have ht : IsCompact D := isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨K,hK⟩ := ht.exists_bound_of_continuousOn
    ((h.continuousOn_fderiv_of_isOpen ho le_rfl).mono hs)
  have hc : Convex ℝ D := (convex_Icc _ _).prod (convex_closedBall _ _)
  refine ⟨max K 0,le_max_right _ _,fun u v x => ?_⟩
  by_cases hx : φ.radius < ‖x‖
  · rw [outside φ ha u x hx,outside φ ha v x hx,sub_zero,norm_zero]
    exact mul_nonneg (le_max_right _ _) dist_nonneg
  have hx' : x ∈ Metric.closedBall (0:Coordinates 4) φ.radius :=
    Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact le_of_not_gt hx)
  have hd := hc.norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (h.differentiableOn le_rfl z (hs hz)).differentiableAt
      (ho.mem_nhds (hs hz))) hK (show ((v:ℝ),x) ∈ D from ⟨v.property,hx'⟩)
        (show ((u:ℝ),x) ∈ D from ⟨u.property,hx'⟩)
  rw [← dist_eq_norm ((u:ℝ),x),Prod.dist_eq,dist_self,max_eq_left dist_nonneg] at hd
  exact hd.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)

private theorem sum_kernel (u : Range a) (x : UnitTorus) :
    (kernel φ u x : ℂ) = ∑ i ∈ mollifierStencil 4 φ.radius,
      (realMollifierDilation4 u φ.φ (torusRepresentative4 1 x + gridPoint 1 i) : ℂ) := by
  have hx : torusRepresentative4 1 x ∈ periodCell 1 := by
    rw [periodCell_eq_pi zero_lt_one]
    exact mem_pi.mpr fun i _ => by
      simpa only [torusRepresentative4,zero_add] using (AddCircle.measurableEquivIco 1 0 (x i)).2
  rw [kernel,torusRealMollifier_cast,torusPeriodizedMollifier]
  exact mollifierPeriodize_eq_stencil le_rfl φ.radius_nonneg _
    (fun y hy => by rw [outside φ ha u y hy,Complex.ofReal_zero]) hx

theorem kernel_scale :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (u v : Range a) (x : UnitTorus),
      dist (kernel φ u x) (kernel φ v x) ≤ K * dist u v := by
  obtain ⟨K,hK,h⟩ := function_scale φ ha
  refine ⟨(mollifierStencil 4 φ.radius).card*K,by positivity,fun u v x => ?_⟩
  rw [← Complex.isometry_ofReal.dist_eq,dist_eq_norm,sum_kernel φ ha,sum_kernel φ ha,
    ← Finset.sum_sub_distrib,mul_assoc]
  apply (norm_sum_le _ _).trans
  rw [← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum (fun i _ => ?_)
  rw [← Complex.ofReal_sub,Complex.norm_real]
  exact h u v _

theorem kernel_space :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (u : Range a) (x y : UnitTorus),
      dist (kernel φ u x) (kernel φ u y) ≤ K * dist x y := by
  have ht : HasCompactSupport φ.φ := by
    apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : Coordinates 4) φ.radius)
    intro z hz
    apply Metric.mem_closedBall.mpr
    rw [dist_zero_right]
    exact le_of_not_gt fun h => hz (φ.support z h)
  obtain ⟨K,hK⟩ := φ.smooth.lipschitzWith_of_hasCompactSupport ht (by simp)
  let A : ℝ≥0 := ⟨K/a^5,by positivity⟩
  refine ⟨((2 * (mollifierStencil 4 φ.radius).card * A : ℝ≥0):ℝ),
    NNReal.coe_nonneg _,fun u x y => ?_⟩
  have hu := ha.trans_le u.property.1
  have hR : LipschitzWith A (realMollifierDilation4 u φ.φ) := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro z w
    rw [Real.dist_eq]
    exact (realMollifierDilation4_increment hu
      (fun z w => by simpa only [Real.dist_eq] using hK.dist_le_mul z w) z w).trans
      (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left K.coe_nonneg (by positivity)
          (pow_le_pow_left₀ ha.le u.property.1 5)) dist_nonneg)
  have hC : LipschitzWith A (fun x => (realMollifierDilation4 u φ.φ x : ℂ)) :=
    Complex.isometry_ofReal.lipschitz.comp hR |>.weaken (by simp)
  have hLip := torusPeriodizedMollifier_lipschitz (L := 1) le_rfl φ.radius_nonneg hC
    (fun z hz => by rw [outside φ ha u z hz,Complex.ofReal_zero])
  rw [← Complex.isometry_ofReal.dist_eq,kernel,torusRealMollifier_cast,torusRealMollifier_cast]
  exact hLip.dist_le_mul x y

end Critical.Shield.RollingNoise
