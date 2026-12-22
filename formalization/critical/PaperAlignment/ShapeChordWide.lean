import PaperAlignment.ShapeChordScalar
import Critical.OriginVelocityRate

/-! The scalar allowance fits strictly in the exponential interval
used for the normalized mass correction. -/
noncomputable section
namespace Critical.Shield.Method.Vary.ShapeGauges
open Tangent.Match Filter
open Gauge.Shot (allowance allowance_top)
variable {β : ℝ}

theorem scalar_allowance (hb : 0 < β) (hu : β ≤ 1) :
    ∀ᶠ A in atTop, 4/β^2 * (allowance β A)^2 + 1/20 + 1/20 ≤ Real.exp A * (19/20) := by
  filter_upwards [(allowance_top hb).eventually (eventually_ge_atTop (4/β^2)),
    (allowance_top hb).eventually (eventually_ge_atTop 2),eventually_ge_atTop (2:ℝ)] with A hc ht ha
  have hx : 0 < allowance β A := Real.exp_pos _
  have he : (allowance β A)^3 * 2 ≤ Real.exp A := by
    refine (mul_le_mul_of_nonneg_left (show 2 ≤ Real.exp 1 by
      linarith only [Real.add_one_le_exp 1]) (by positivity : 0 ≤ (allowance β A)^3)).trans ?_
    unfold allowance
    rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
    norm_num
    nlinarith only [ha,hu]
  have hi := mul_le_mul_of_nonneg_right hc (sq_nonneg (allowance β A))
  have hm := Real.add_one_le_exp A
  nlinarith only [hm,ha,hi,he]

end Critical.Shield.Method.Vary.ShapeGauges
end