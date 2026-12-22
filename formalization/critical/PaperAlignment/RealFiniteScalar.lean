import PaperAlignment.RealFiniteLayerTime

/-! The Euler constant in the exponential-integral normalization. -/
noncomputable section
namespace Critical.TwoLoop.Return.FinitePart
open Filter MeasureTheory Set PAM4D FixedMass Modes
open scoped Topology Matrix
set_option maxHeartbeats 550000
local notation "X" => Coordinates 4
variable (m : UnitTorusMollifier) {t : ℝ} {Q : Entries}

open Layer

def eulerConstant : ℝ := -(∫ u in Ioi (0:ℝ), Real.log u * Real.exp (-u))

theorem log_exponential :
    IntegrableOn (fun u => Real.log u * Real.exp (-u)) (Ioi (0:ℝ)) := by
  apply ((left_both zero_lt_one).integral_prod_right.sub
    (right_both zero_lt_one).integral_prod_right).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  simpa only [Real.log_one,sub_zero] using layer_difference zero_lt_one hu

theorem scalar_finite {a : ℝ} (ha : 0 < a) :
    (∫ t in Ioc 0 1, localHeat a t) - (∫ t in Ioi 1, t⁻¹ - localHeat a t) =
      -eulerConstant - Real.log a := by
  have he : (∫ t in Ioc 0 1, localHeat a t) =
      ∫ u in Ioi 0, ∫ t in Ioc 0 1, left a t u := by
    rw [← integral_integral_swap (left_both ha)]
    exact setIntegral_congr_fun measurableSet_Ioc fun _ ht => (left_slice ha ht.1).symm
  have hf : (∫ t in Ioi 1, t⁻¹ - localHeat a t) =
      ∫ u in Ioi 0, ∫ t in Ioi 1, right a t u := by
    rw [← integral_integral_swap (right_both ha)]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ ht =>
      (right_slice ha (zero_lt_one.trans ht)).symm
  erw [he,hf,← integral_sub (left_both ha).integral_prod_right (right_both ha).integral_prod_right]
  calc
    _ = ∫ u in Ioi 0, (Real.log u - Real.log a) * Real.exp (-u) :=
      setIntegral_congr_fun measurableSet_Ioi fun _ hu => layer_difference ha hu
    _ = _ := by
      simp_rw [sub_mul]
      rw [integral_sub log_exponential ((integrableOn_exp_neg_Ioi 0).const_mul _),
        integral_const_mul, integral_exp_neg_Ioi_zero, mul_one,eulerConstant,neg_neg]

end Critical.TwoLoop.Return.FinitePart
end
