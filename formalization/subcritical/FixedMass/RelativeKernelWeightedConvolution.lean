import FixedMass.CumulantWeightedTransport
import FixedMass.Model
import PAM4D.TaggedThirdRawDuhamelBounded

/-! Weighted Young inequality for two continuous relative-coordinate
kernels, using the same diameter weight as the cumulant hierarchy. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def relativeKernelConvolution {n : ℕ} (F G : (Fin n → UnitTorus) → ℂ) (z : Fin n → UnitTorus) : ℂ :=
  ∫ y,F (z-y)*G y

theorem continuous_relativeKernelConvolution {n : ℕ} {F G : (Fin n → UnitTorus) → ℂ}
    (hF : Continuous F) (hG : Continuous G) : Continuous (relativeKernelConvolution F G) := by
  have h := continuous_parametric_integral_of_continuous
    (μ := (volume : Measure (Fin n → UnitTorus))) (f := fun z y ↦ F (z-y)*G y)
    ((hF.comp (continuous_fst.sub continuous_snd)).mul (hG.comp continuous_snd)) isCompact_univ
  simpa only [Measure.restrict_univ,relativeKernelConvolution] using h

set_option maxHeartbeats 850000 in
theorem relativeKernelConvolution_weightedL1_le {n : ℕ} {r : ℝ} (hr : 0 < r)
    (p : ℕ) {F G : (Fin n → UnitTorus) → ℂ} (hF : Continuous F) (hG : Continuous G) :
    uvWeightedL1 volume (uvScaledExteriorWeight r p) (relativeKernelConvolution F G) ≤
      uvWeightedL1 volume (uvScaledExteriorWeight r p) F * uvWeightedL1 volume (uvScaledExteriorWeight r p) G := by
  let Z := Fin n → UnitTorus
  let w := uvScaledExteriorWeight (n := n) (L := 1) r p
  let h (z y : Z) := w z*(‖F (z-y)‖*‖G y‖)
  have hw : Continuous w := uvScaledExteriorWeight_continuous r p 1
  have hw₀ (z : Z) : 0 ≤ w z := zero_le_one.trans (uvScaledExteriorWeight_one_le hr p z)
  have hH : Continuous (uncurry h) := (hw.comp continuous_fst).mul
    ((hF.norm.comp (continuous_fst.sub continuous_snd)).mul (hG.norm.comp continuous_snd))
  have hHm : Measurable (uncurry h) := (hw.measurable.comp measurable_fst).mul
    ((hF.measurable.norm.comp (measurable_fst.sub measurable_snd)).mul (hG.measurable.norm.comp measurable_snd))
  have hint {J : Z → ℝ} (hJ : Continuous J) : Integrable J :=
    hJ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨S,hS⟩ := (isCompact_range hH.norm).bddAbove
  have hI : Integrable (uncurry h) ((volume : Measure Z).prod volume) :=
    (integrable_const S).mono' hHm.aestronglyMeasurable (.of_forall fun x ↦ hS (mem_range_self x))
  have hDom (z : Z) : w z*‖relativeKernelConvolution F G z‖ ≤ ∫ y,h z y := by
    dsimp only [relativeKernelConvolution,h]
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (hw₀ z)
    simpa only [norm_mul] using norm_integral_le_integral_norm (fun y : Z ↦ F (z-y)*G y)
  have hSlice (y : Z) : (∫ z,h z y) ≤ (∫ z,w z*‖F z‖)*(w y*‖G y‖) := by
    let e := MeasurableEquiv.addLeft y
    have he : MeasurePreserving e (volume : Measure Z) volume :=
      volume_preserving_pi fun j ↦ measurePreserving_add_left volume (y j)
    have hEq : (∫ z,h z y) = ∫ z,w (z+y)*(‖F z‖*‖G y‖) := by
      have hh := he.integral_comp' (fun z : Z ↦ h z y)
      change (∫ z : Z,w (y+z)*(‖F (y+z-y)‖*‖G y‖)) = _ at hh
      simpa only [add_comm y,add_sub_cancel_right] using hh.symm
    rw [hEq,← integral_mul_const]
    refine integral_mono (hint ((hw.comp (continuous_id.add continuous_const)).mul
      (hF.norm.mul continuous_const))) ((hint (hw.mul hF.norm)).mul_const _) fun z ↦ ?_
    exact (mul_le_mul_of_nonneg_right (uvScaledExteriorWeight_add hr p z y)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq (by ring)
  change (∫ z,w z*‖relativeKernelConvolution F G z‖) ≤ _
  calc
    _ ≤ ∫ z,∫ y,h z y := integral_mono (hint (hw.mul (continuous_relativeKernelConvolution hF hG).norm))
      hI.integral_prod_left hDom
    _ = ∫ y,∫ z,h z y := integral_integral_swap hI
    _ ≤ ∫ y,(∫ z,w z*‖F z‖)*(w y*‖G y‖) := integral_mono hI.integral_prod_right
      ((hint (hw.mul hG.norm)).const_mul _) hSlice
    _ = _ := integral_const_mul _ _

end FixedMass
