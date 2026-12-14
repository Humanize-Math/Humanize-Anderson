import FixedMass.TalentiOptimal
import FixedMass.TalentiNormalize

/-! Compactly supported real test functions used in the spectral argument
of v9. The extension to H¹ preserves every positive admissible coefficient,
so compact smooth tests already detect the sharp constant. -/

open MeasureTheory PAM4D
open scoped ContDiff

namespace FixedMass

theorem exists_talenti_compact_test {C : ℝ} (hC : Real.sqrt sobolevSq < C) :
    ∃ u : Coordinates 4 → ℝ, ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧
      gradientEnergy4 (talentiPartial u) < C * Real.sqrt (∫ x, (u x)^4) := by
  by_contra! h
  have hext := sobolev_four_extend ((Real.sqrt_nonneg _).trans_lt hC) h
  exact (not_le.mpr hC) (sobolev_four_constant_le fun u du hu hd hw ↦ (hext u du hu hd hw).2)

/-- The normalized near-minimizers used at the start of the upper-coupling
part of the spectral proof. Both ends of the interval are explicit. -/
theorem exists_talenti_near_optimizer {η : ℝ} (hη : 0 < η) :
    ∃ w : Coordinates 4 → ℝ, ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧
      (∫ x, (w x)^2) = 1 ∧ 0 < Real.sqrt (∫ x, (w x)^4) ∧
      Real.sqrt sobolevSq ≤ gradientEnergy4 (talentiPartial w) / Real.sqrt (∫ x, (w x)^4) ∧
      gradientEnergy4 (talentiPartial w) / Real.sqrt (∫ x, (w x)^4) < Real.sqrt sobolevSq + η := by
  obtain ⟨u, hu, hc, hlt⟩ := exists_talenti_compact_test (lt_add_of_pos_right _ hη)
  obtain ⟨w, hw, hcomp, hnorm, hpos, hupper⟩ := talenti_normalize hu hc hlt
  exact ⟨w, hw, hcomp, hnorm, hpos, (le_div_iff₀ hpos).mpr (talenti_smooth_four w hw hcomp),
    (div_lt_iff₀ hpos).mpr hupper⟩

end FixedMass
