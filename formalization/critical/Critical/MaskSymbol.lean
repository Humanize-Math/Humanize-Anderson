import Critical.MaskSymbolKernel
import Critical.MaskMoments
import FixedMass.ScreeningCorrectionMoment

/-!
# Uniform second moments for anisotropic screening

The constant works simultaneously for the full matrix cube and every
positive time up to one. The kernel's unweighted bound may depend on time.
-/
noncomputable section
namespace Critical.Shield
open PAM4D FixedMass Modes MeasureTheory
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 650000

theorem corr_moment :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {G : KineticMatrix} (hG : matrixCube G (1/8)) {t : ℝ},
      0 < t → t ≤ 1 → HasMoment (Screen.corr (matrixHeat G hG) t) C := by
  obtain ⟨B,hB,hDecay⟩ := Symbol.power_decay
  obtain ⟨E,hE,hMoment⟩ := exists_torusSecondMoment_le_of_power_bounds
  obtain ⟨_,_,hSum⟩ := Symbol.coeff_sum
  refine ⟨E*B,mul_nonneg hE hB,?_⟩
  intro G hG t ht ht₁
  obtain ⟨r, hr, hr₁, rfl⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ t = r^2 :=
    ⟨Real.sqrt t, Real.sqrt_pos.mpr ht, Real.sqrt_le_iff.mpr ⟨zero_le_one,by simpa⟩,
      (Real.sq_sqrt ht.le).symm⟩
  let a := Symbol.coeff G r
  have ha : Summable (fun k => ‖a k‖) := (hSum hG hr hr₁).1
  let V (x : UnitTorus) := ‖Symbol.kernel a (x,0)‖
  have hc : Continuous V :=
    ((Symbol.continuous_kernel ha).comp (continuous_id.prodMk continuous_const)).norm
  have hV (x : UnitTorus) : V x ≤ B/r^6 ∧ dist x 0^8 * V x ≤ B*r^2 := by
    rw [show V x = ‖Symbol.unitKernelSeries a x‖ from congrArg norm (Symbol.kernel_zero a x)]
    exact hDecay hG hr hr₁ x
  have hm := hMoment hB hr V hc (fun _ => norm_nonneg _) hV
  let d : Moments (E*B) :=
    { N := Symbol.kernel a
      B := ∑' k, ‖a k‖
      bound_nonneg := tsum_nonneg fun _ => norm_nonneg _
      measurable := Symbol.measurable_kernel ha
      bounded := Symbol.kernel_norm_le ha
      row := .of_forall fun x => (Symbol.kernel_second_moments a x).1.le.trans hm
      column := .of_forall fun x => (Symbol.kernel_second_moments a x).2.le.trans hm }
  exact ⟨d, Symbol.eq_kernel ha _ (Screen.corr_repr (matrixHeat G hG) ht)⟩

end Critical.Shield
