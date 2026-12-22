import PaperAlignment.RealFiniteLayerProduct

/-! Explicit evaluation of the transposed sections. -/
noncomputable section
namespace Critical.TwoLoop.Return.FinitePart
open Filter MeasureTheory Set PAM4D FixedMass Modes
open scoped Topology Matrix
set_option maxHeartbeats 550000
local notation "X" => Coordinates 4
variable (m : UnitTorusMollifier) {t : ℝ} {Q : Entries}

namespace Layer
variable {a u : ℝ}

theorem left_time (ha : 0 < a) (hu : 0 < u) :
    (∫ t in Ioc 0 1, left a t u) = (∫ t in Ioc (a/u) 1, t⁻¹) * Real.exp (-u) := by
  calc
    _ = ∫ t in Ioc (0:ℝ) 1,
        (Ioi (a/u)).indicator (fun t => t⁻¹ * Real.exp (-u)) t := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro t ht
      have he : a/t < u ↔ a/u < t := by
        rw [div_lt_iff₀ ht.1,div_lt_iff₀ hu,mul_comm u]
      simp only [left,he,indicator,Ioi,mem_setOf_eq,div_eq_mul_inv (Real.exp (-u)),mul_comm]
    _ = _ := by
      have he : Ioi (a/u) ∩ Ioc 0 1 = Ioc (a/u) 1 := by
        ext t
        exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,(div_pos ha hu).trans h.1,h.2⟩⟩
      rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
        he,integral_mul_const]

theorem right_time (hu : 0 < u) (a : ℝ) :
    (∫ t in Ioi 1, right a t u) = (∫ t in Ioc 1 (a/u), t⁻¹) * Real.exp (-u) := by
  calc
    _ = ∫ t in Ioi (1:ℝ),
        (Iic (a/u)).indicator (fun t => t⁻¹ * Real.exp (-u)) t := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      have hp : 0 < t := zero_lt_one.trans ht
      have he : a/t < u ↔ a/u < t := by
        rw [div_lt_iff₀ hp,div_lt_iff₀ hu,mul_comm u]
      by_cases hl : a/u < t
      · rw [indicator_of_not_mem (show t ∉ Iic (a/u) from not_le.mpr hl)]
        simp only [right,left,if_pos (he.mpr hl),sub_self]
      rw [indicator_of_mem (show t ∈ Iic (a/u) from le_of_not_gt hl)]
      simp only [right,left,if_neg (mt he.mp hl),sub_zero,div_eq_mul_inv (Real.exp (-u)),mul_comm]
    _ = _ := by
      rw [integral_indicator measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic,
        inter_comm,Ioi_inter_Iic,integral_mul_const]

theorem layer_difference (ha : 0 < a) (hu : 0 < u) :
    (∫ t in Ioc 0 1, left a t u) - (∫ t in Ioi 1, right a t u) =
      (Real.log u - Real.log a) * Real.exp (-u) := by
  rw [left_time ha hu,right_time hu,← sub_mul,show ((∫ t in Ioc (a/u) 1, t⁻¹) - (∫ t in Ioc 1 (a/u), t⁻¹)) =
    ∫ t in (a/u)..1, t⁻¹ from rfl,integral_inv_of_pos (div_pos ha hu) zero_lt_one,
    one_div,Real.log_inv,Real.log_div ha.ne' hu.ne',neg_sub]
end Layer

end Critical.TwoLoop.Return.FinitePart
end
