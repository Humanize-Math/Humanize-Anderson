import PaperAlignment.FormUnitError

/-! The additional observation level has relative radius one. Its
uniform weighted error follows from boundedness of the limit operator. -/
noncomputable section
namespace Critical.Form.Units
open FixedMass PAM4D MeasureTheory Filter Set Critical.Shield.Alarm.Weighted
open scoped ENNReal InnerProductSpace Topology
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 3000

local notation "heat" => rareEuclideanHeatAtTime

theorem heat_sup (t : ℝ) (u : PaperTest) :
    ∀ᵐ x ∂(volume : Measure X), ‖heat t u.asL2 x‖ ≤ u.size := by
  have hh (x : X) : ‖u.f x‖ ≤ u.size := by
    refine le_trans (le_mul_of_one_le_left (norm_nonneg _) ?_) (u.point x)
    exact one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))
  filter_upwards [rareEuclideanHeatAtTime_coe_of_toLp t u.f u.square_integrable] with x hx
  rw [PaperTest.asL2,hx]
  exact rareScaledHeatFn_bound t u.f hh x

theorem pairing_bound (t : ℝ) (h : H) (u v : PaperTest) :
    ‖∫ x,h x*(heat t u.asL2 x * heat t v.asL2 x)‖ ≤ ‖h‖ * (u.size * ‖v.asL2‖) := by
  let f := heat t u.asL2
  let g := heat t v.asL2
  let k (x : X) := f x * g x
  have hk : ∀ᵐ x ∂(volume : Measure X), ‖k x‖ ≤ u.size*‖g x‖ := by
    filter_upwards [heat_sup t u] with x hx
    rw [show k x = f x*g x from rfl,norm_mul]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  have hi : MemLp k 2 volume := by
    refine ((Lp.memLp g).norm.const_mul u.size).mono'
      ((Lp.stronglyMeasurable f).mul (Lp.stronglyMeasurable g)).aestronglyMeasurable ?_
    exact hk
  let w := hi.toLp k
  have he : (∫ x,h x*(f x*g x)) = ⟪h,w⟫_ℝ := by
    rw [pairing]
    apply integral_congr_ae
    filter_upwards [hi.coeFn_toLp] with x hx
    exact congrArg (h x * ·) hx.symm
  have hb : ‖w‖ ≤ u.size*‖g‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hk,hi.coeFn_toLp] with x hx hy
    rwa [hy]
  rw [he]
  refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hb.trans ?_) (norm_nonneg _))
  exact mul_le_mul_of_nonneg_left (((heat t).le_opNorm _).trans
    ((mul_le_mul_of_nonneg_right (rareEuclideanHeatAtTime_norm_le t) (norm_nonneg _)).trans_eq (one_mul _))) u.nonneg

theorem first_error (T : Op) (h : H) (t : ℝ) :
    ∃ C ≥ 0, ∀ u v : PaperTest,
      ‖⟪T u.asL2,v.asL2⟫_ℝ-(∫ x,h x*(heat t u.asL2 x * heat t v.asL2 x))‖ ≤
        C*u.size*v.size := by
  obtain ⟨B,hB,hb⟩ := exists_rareWeightedL2_bound
  have he (u : PaperTest) : ‖u.asL2‖ ≤ B*u.size := by
    apply hb
    filter_upwards [u.square_integrable.coeFn_toLp] with x hx
    rw [PaperTest.asL2,hx]
    exact u.point x
  refine ⟨‖T‖*B^2+‖h‖*B,by positivity,fun u v => ?_⟩
  have hu := u.nonneg
  have hv := v.nonneg
  have h₁ := (norm_inner_le_norm (𝕜 := ℝ) (T u.asL2) v.asL2).trans
    (mul_le_mul ((T.le_opNorm u.asL2).trans (mul_le_mul_of_nonneg_left (he u) (norm_nonneg _)))
      (he v) (norm_nonneg _) (by positivity))
  have h₂ := (pairing_bound t h u v).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (he v) hu) (norm_nonneg _))
  exact (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

end Critical.Form.Units
