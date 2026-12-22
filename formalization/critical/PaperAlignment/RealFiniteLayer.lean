import PaperAlignment.RealFiniteMass

/-! Positive sectors in the exponential layer-cake representation. -/
noncomputable section
namespace Critical.TwoLoop.Return.FinitePart
open Filter MeasureTheory Set PAM4D FixedMass Modes
open scoped Topology Matrix
set_option maxHeartbeats 550000
local notation "X" => Coordinates 4
variable (m : UnitTorusMollifier) {t : ℝ} {Q : Entries}

namespace Layer
variable {a u : ℝ}

def left (a t u : ℝ) := if a / t < u then Real.exp (-u) / t else 0
def right (a t u : ℝ) := Real.exp (-u) / t - left a t u

theorem exp_int (t : ℝ) :
    Integrable (fun u => Real.exp (-u) / t) (volume.restrict (Ioi 0)) :=
  (integrableOn_exp_neg_Ioi 0).div_const t

theorem left_int (a t : ℝ) : Integrable (left a t) (volume.restrict (Ioi 0)) :=
  (exp_int t).indicator measurableSet_Ioi

theorem left_slice (ha : 0 < a) (ht : 0 < t) :
    (∫ u in Ioi 0, left a t u) = localHeat a t := by
  change (∫ u in Ioi 0, (Ioi (a/t)).indicator (fun u => Real.exp (-u) / t) u) = _
  rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_left.mpr (Ioi_subset_Ioi (div_pos ha ht).le),integral_div,
    integral_exp_neg_Ioi]
  rfl

theorem right_slice (ha : 0 < a) (ht : 0 < t) :
    (∫ u in Ioi 0, right a t u) = t⁻¹ - localHeat a t := by
  rw [show right a t = fun u => Real.exp (-u)/t - left a t u from rfl,
    integral_sub (exp_int t) (left_int a t),left_slice ha ht,integral_div,
    integral_exp_neg_Ioi_zero,one_div]

theorem left_bound (ha : 0 < a) (ht : 0 < t) : localHeat a t ≤ a⁻¹ := by
  rw [localHeat, Real.exp_neg,div_eq_mul_inv,← mul_inv]
  have h := Real.add_one_le_exp (a/t)
  exact inv_anti₀ ha ((div_le_iff₀ ht).mp (by linarith only [h] : a/t ≤ Real.exp (a/t)))

theorem right_bound (a : ℝ) (ht : 0 < t) :
    t⁻¹ - localHeat a t ≤ a * t ^ (-2 : ℝ) := by
  rw [Real.rpow_neg ht.le,Real.rpow_two,localHeat,← one_div t,← sub_div]
  have he : 1 - Real.exp (-(a/t)) ≤ a/t := by linarith only [Real.add_one_le_exp (-(a/t))]
  exact (div_le_div_of_nonneg_right he ht.le).trans_eq (by ring)
end Layer

end Critical.TwoLoop.Return.FinitePart
end
