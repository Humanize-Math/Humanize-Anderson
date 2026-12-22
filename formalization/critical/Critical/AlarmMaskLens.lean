import Critical.AlarmRawWindow
import Critical.AlarmMaskChart

/-! Compact lifts and the region on which an enlarged physical
cutoff is identically one. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Filter Metric
open scoped ENNReal NNReal FixedMass InnerProductSpace Topology
set_option maxHeartbeats 960000


local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

private theorem point_project (b : Window) (y : UnitTorus) :
    rareRoughCellProjection (Real.sqrt b.t) b.z (b.point y) = y := by
  letI : Fact (0 < b.L) := ⟨b.lpos⟩
  have he : b.L⁻¹ = Real.sqrt b.t := inv_inv _
  rw [rareRoughCellProjection,← he,Window.point,← rareCenteredRepresentative_dilation,
    rareTorusDilation_expansion,torusProjection4_rareCenteredRepresentative,add_sub_cancel]

theorem mask_lens (k : RareWeakPDETest) :
    ∃ (c : Lens) (A M:ℝ), 0 ≤ A ∧ 0 ≤ M ∧ (∀ y, k.value y*c.cut y = k.value y) ∧
      ∀ᶠ L:ℝ in atTop, ∀ b : Window, b.L = L → ∀ᵐ y ∂(volume : Measure UnitTorus),
        ‖b.view.adjoint k.asLp y‖ ≤ b.t⁻¹*M ∧
        (A*Real.sqrt b.t < dist y b.z → b.view.adjoint k.asLp y = 0) ∧
        (dist y b.z ≤ (2*A+1)*Real.sqrt b.t → c.onTorus (Real.sqrt b.t) b.z y = 1) := by
  obtain ⟨D,hD⟩ := k.compact.exists_bound_of_continuousOn continuous_id.continuousOn
  obtain ⟨M,hM⟩ := k.compact.exists_bound_of_continuous k.smooth.continuous
  let A := max D 0
  have hA : 0 ≤ A := le_max_right _ _
  have hx (x) (hx : x ∈ tsupport k.value) : ‖x‖ ≤ A :=
    (hD x hx).trans (le_max_left _ _)
  let s := closedBall (0:Coordinates 4) (2*A+1)
  have hc : IsCompact s := isCompact_closedBall _ _
  have hh : s.Nonempty := ⟨0,mem_closedBall_self (by positivity)⟩
  let c := Lens.cone hc hh zero_lt_one
  refine ⟨c,A,M,hA,(norm_nonneg _).trans (hM 0),?_,?_⟩
  · intro y
    by_cases h : k.value y = 0
    · rw [h,zero_mul]
    have he : y ∈ s := mem_closedBall.mpr (by
      rw [dist_zero_right]; linarith only [hx _ (subset_tsupport _ h),hA])
    rw [show c.cut y = 1 from Lens.cone_one hc hh _ he,mul_one]
  filter_upwards [eventually_gt_atTop (2*(2*A+1)),eventually_gt_atTop (2*(c.width+1))]
    with L hL hL' b he
  subst L
  let r := Real.sqrt b.t
  have hr : 0 < r := Real.sqrt_pos.mpr b.pos
  have hw (x : ℝ) (h : 2*x < b.L) : r*x < 1/2 := by
    change 2*x < r⁻¹ at h
    rw [← one_div,lt_div_iff₀ hr] at h
    linarith only [h]
  have hs : tsupport k.value ⊆ rareCenteredOpenCell b.L := by
    intro x h i _
    have hi : |x i| ≤ A := (Real.norm_eq_abs _).symm.trans_le
      ((norm_le_pi_norm x i).trans (hx x h))
    exact ⟨by linarith only [hL,neg_abs_le (x i),hi,hA],
      by linarith only [hL,le_abs_self (x i),hi,hA]⟩
  have h₀ : rareRoughCellProjection r b.z 0 = b.z := by
    rw [rareRoughCellProjection,smul_zero,
      show torusProjection4 1 0 = 0 by ext i; simp [torusProjection4],add_zero]
  filter_upwards [b.test_lift k hs] with y hy
  rw [hy,b.testC_eq k hs]
  refine ⟨?_,?_,?_⟩
  · rw [Complex.norm_real,norm_mul,Real.norm_of_nonneg (inv_nonneg.mpr b.pos.le)]
    exact mul_le_mul_of_nonneg_left (hM _) (inv_nonneg.mpr b.pos.le)
  · intro h
    by_cases hz : k.value (b.point y) = 0
    · rw [hz,mul_zero,Complex.ofReal_zero]
    have hd := dist_rareRoughCellProjection_le hr.le b.z (b.point y) 0
    rw [h₀,point_project,dist_zero_right] at hd
    exact (not_le_of_gt h (hd.trans ((mul_le_mul_of_nonneg_left
      (hx _ (subset_tsupport _ hz)) hr.le).trans_eq (mul_comm _ _)))).elim
  · intro h
    have hl := hw _ hL
    have hd : dist (0:Coordinates 4) (Lens.coord r b.z y) ≤ 2*A+1 := by
      apply (rareRoughCellProjection_dist_le_iff hr b.z y _ (by rwa [norm_zero,zero_add])).mp
      rw [h₀,dist_comm,mul_comm]
      exact h
    rw [Lens.onTorus,dif_pos (show 0 < r ∧ r*(c.width+1) < 1/2 from ⟨hr,hw _ hL'⟩)]
    exact Lens.cone_one hc hh zero_lt_one (mem_closedBall.mpr (by rwa [dist_comm]))

end Critical.Shield.Alarm

