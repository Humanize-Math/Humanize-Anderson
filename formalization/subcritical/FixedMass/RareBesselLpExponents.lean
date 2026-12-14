import FixedMass.RareBesselLpOperators

/-! The two Hölder exponents and the interpolation between L² and L⁴
in the limiting form-domain bootstrap. -/

open Filter Function MeasureTheory PAM4D Set TopologicalSpace
open scoped BigOperators ENNReal Topology

noncomputable section
namespace FixedMass

set_option maxHeartbeats 450000

def rareBesselInputExponent (q : ℝ≥0∞) : ℝ≥0∞ := ((2 : ℝ≥0∞)⁻¹+q⁻¹)⁻¹

theorem inv_rareBesselInputExponent (q : ℝ≥0∞) :
    (2 : ℝ≥0∞)⁻¹+q⁻¹=(rareBesselInputExponent q)⁻¹ := by
  simp only [rareBesselInputExponent,inv_inv]

instance rareBesselInputExponent_holder (q : ℝ≥0∞) :
    ENNReal.HolderTriple (2 : ℝ≥0∞) q (rareBesselInputExponent q) :=
  ⟨inv_rareBesselInputExponent q⟩

theorem rareBesselInputExponent_bounds {q : ℝ≥0∞} (hq : 2 < q) (hqT : q < ⊤) :
    1 < rareBesselInputExponent q ∧ rareBesselInputExponent q < 2 := by
  have hI : q⁻¹ < (2 : ℝ≥0∞)⁻¹ := ENNReal.inv_lt_inv.mpr hq
  have hQ : 0 < q⁻¹ := ENNReal.inv_pos.mpr hqT.ne
  constructor
  · apply ENNReal.inv_lt_one.mp
    rw [← inv_rareBesselInputExponent]
    exact (ENNReal.add_lt_add_left (by simp) hI).trans_eq (by
      rw [← two_mul,ENNReal.mul_inv_cancel (by norm_num) (by simp)])
  · apply ENNReal.inv_lt_inv.mp
    rw [← inv_rareBesselInputExponent]
    exact (ENNReal.add_lt_add_left (by simp) hQ).trans_eq' (add_zero _).symm

theorem memLp_between_two_four_rare {g : Coordinates 4 → ℝ} (h₂ : MemLp g 2 volume)
    (h₄ : MemLp g 4 volume) {q : ℝ≥0∞} (hq₂ : 2 ≤ q) (hq₄ : q ≤ 4) : MemLp g q volume := by
  have hqT : q ≠ ⊤ := (hq₄.trans_lt (by simp)).ne
  have hq0 : q ≠ 0 := (zero_lt_two.trans_le hq₂).ne'
  apply (integrable_norm_rpow_iff h₂.aestronglyMeasurable hq0 hqT).mp
  have hI₂ := h₂.integrable_norm_rpow (by norm_num) (by simp)
  have hI₄ := h₄.integrable_norm_rpow (by norm_num) (by simp)
  have hLo : (2 : ℝ) ≤ q.toReal := by
    simpa only [ENNReal.toReal_ofNat] using ENNReal.toReal_mono hqT hq₂
  have hHi : q.toReal ≤ (4 : ℝ) := by
    simpa only [ENNReal.toReal_ofNat] using ENNReal.toReal_mono (by simp : (4 : ℝ≥0∞) ≠ ⊤) hq₄
  refine (hI₂.add hI₄).mono'
    ((Real.continuous_rpow_const (by positivity : 0 ≤ q.toReal)).comp_aestronglyMeasurable
      h₂.aestronglyMeasurable.norm) (.of_forall fun x => ?_)
  change ‖‖g x‖ ^ q.toReal‖ ≤ ‖g x‖ ^ (2 : ℝ≥0∞).toReal + ‖g x‖ ^ (4 : ℝ≥0∞).toReal
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),ENNReal.toReal_ofNat,ENNReal.toReal_ofNat]
  by_cases hx : ‖g x‖ ≤ 1
  · by_cases h : ‖g x‖ = 0
    · rw [h,Real.zero_rpow (by linarith : q.toReal ≠ 0)]
      exact add_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (by norm_num) _)
    · exact (Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h)) hx hLo).trans
        (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _))
  · exact (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hx) hHi).trans
      (le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) _))

end FixedMass
