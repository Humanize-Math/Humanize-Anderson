import PaperAlignment.EllipsePolarBasic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Lebesgue measure on one coordinate plane pushes forward under
squared radius to constant density on the positive half-line.
The disk area cancels later, so its value is not needed. -/
noncomputable section
namespace Critical.Shape.Ellipse
open MeasureTheory Set PAM4D
open scoped ENNReal
set_option maxHeartbeats 550000
local notation "X" => PAM4D.Coordinates 4
local notation "Y" => PAM4D.Coordinates 2

open scoped Pointwise

def planeSq (x : Y) := x 0 ^ 2 + x 1 ^ 2
def disk := planeSq ⁻¹' Iio 1
def area := volume disk

theorem plane_cont : Continuous planeSq := by unfold planeSq; fun_prop

theorem area_finite : area ≠ ∞ := by
  have hb : disk ⊆ Metric.closedBall (0 : Y) 1 := by
    intro x hx
    change x 0 ^ 2 + x 1 ^ 2 < 1 at hx
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs,abs_le]
    fin_cases i <;> norm_num <;> constructor <;> nlinarith
  exact ((measure_mono hb).trans_lt (measure_closedBall_lt_top (μ:=volume))).ne

theorem area_nonzero : area ≠ 0 := by
  have ho : IsOpen disk := isOpen_Iio.preimage plane_cont
  exact (ho.measure_pos volume ⟨0,by simp [disk,planeSq]⟩).ne'

theorem plane_ball {b : ℝ} (hb : 0 < b) :
    planeSq ⁻¹' Iio b = Real.sqrt b • disk := by
  let c := Real.sqrt b
  have hc : 0 < c := Real.sqrt_pos.mpr hb
  have hc' : c^2 = b := Real.sq_sqrt hb.le
  have he (x : Y) : planeSq (c • x) = b * planeSq x := by
    simp only [planeSq,Pi.smul_apply,smul_eq_mul,mul_pow,hc',mul_add]
  ext x
  constructor
  · intro hx
    refine ⟨c⁻¹ • x,?_,smul_inv_smul₀ hc.ne' x⟩
    change planeSq (c⁻¹ • x) < 1
    apply lt_of_mul_lt_mul_left _ hb.le
    rw [← he,smul_inv_smul₀ hc.ne',mul_one]
    exact hx
  rintro ⟨y,hy,rfl⟩
  change planeSq (c • y) < b
  rw [he]
  exact mul_lt_of_lt_one_right hb hy

theorem plane_distribution (b : ℝ) :
    (volume.map planeSq) (Iio b) = area * ENNReal.ofReal b := by
  rw [Measure.map_apply plane_cont.measurable measurableSet_Iio]
  by_cases hb : 0 < b
  · rw [plane_ball hb,Measure.addHaar_smul_of_nonneg volume (Real.sqrt_nonneg b)]
    simp [Module.finrank_pi,Real.sq_sqrt hb.le,area,mul_comm]
  have he : planeSq ⁻¹' Iio b = ∅ := by
    ext x
    exact iff_of_false (not_lt.mpr ((le_of_not_gt hb).trans
      (show 0 ≤ planeSq x by unfold planeSq; positivity))) (by simp)
  rw [he,measure_empty,ENNReal.ofReal_of_nonpos (le_of_not_gt hb),mul_zero]

theorem plane_measure : MeasurePreserving planeSq volume
    (area • (volume.restrict (Ioi (0 : ℝ)))) := by
  let ρ := area • volume.restrict (Ioi (0 : ℝ))
  have hr (b : ℝ) : ρ (Iio b) = area * ENNReal.ofReal b := by
    simp only [ρ, Measure.smul_apply, Measure.restrict_apply measurableSet_Iio,
      Iio_inter_Ioi,Real.volume_Ioo,sub_zero,smul_eq_mul]
  have hf (b : ℝ) := ENNReal.mul_ne_top area_finite (ENNReal.ofReal_ne_top (r:=b))
  refine ⟨plane_cont.measurable, Eq.symm (Measure.ext_of_Ico' ρ _ ?_ ?_)⟩
  · intro a b _
    exact ((measure_mono Ico_subset_Iio_self).trans_lt
      (lt_top_iff_ne_top.mpr (by rw [hr];exact hf b))).ne
  intro a b hab
  rw [← Iio_diff_Iio,measure_diff (Iio_subset_Iio hab.le) measurableSet_Iio.nullMeasurableSet
    (by rw [hr];exact hf a), measure_diff (Iio_subset_Iio hab.le) measurableSet_Iio.nullMeasurableSet
    (by rw [plane_distribution];exact hf a),hr,hr,plane_distribution,plane_distribution]

end Critical.Shape.Ellipse
end
