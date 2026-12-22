import Critical.TransitArcShapeSlope

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

namespace Shape
variable {s t x q h v m u r A B D E : ℝ}
local notation "F" => correctionSymbol

theorem next_le (ht : 0 < t) (hx : 0 < x) :
    x*|next t x| ≤ (t*x+3)*(t*F t x) := by
  have hf := correctionSymbol_pos ht hx
  have he := (scale ht hx).1
  rw [next,abs_div,abs_of_pos hx,mul_div_cancel₀ _ hx.ne']
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_neg,abs_of_pos (by positivity : 0 < t*x+2*t*F t x),
    abs_of_pos (mul_pos ht hf)]
  refine (add_le_add (mul_le_mul (show t*x+2*t*F t x ≤ t*x+2 by linarith only [he])
    (first_le ht hx) (abs_nonneg _) (by positivity)) le_rfl).trans_eq ?_
  ring

theorem cost (ht : 0 < t) (hx : 0 < x) :
    (2+t*x)^2*(t*F t x) ≤ 64 := by
  have h := (le_div_iff₀ ht).mp (corrSqCost ht hx)
  linarith only [h]

theorem third_le (ht : 0 < t) (hx : 0 < x) :
    x^2*|third t x| ≤ 512 := by
  have hf := correctionSymbol_pos ht hx
  have he := (scale ht hx).1
  have hu := first_le ht hx
  have hp : |1+first t x| ≤ 2 :=
    (abs_add_le _ _).trans (by rw [abs_one]; linarith only [hu,he])
  rw [third,abs_div,abs_of_pos hx,sq,mul_assoc,mul_div_cancel₀ _ hx.ne']
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) hx.le).trans ?_
  rw [abs_mul,abs_neg,abs_of_pos (by positivity : 0 < 1+t*x+2*t*F t x),
    abs_mul,abs_mul (2*t),abs_of_pos (by positivity : 0 < 2*t),mul_add x,
    mul_left_comm x (1+t*x+2*t*F t x)]
  have h₁ := mul_le_mul (show 1+t*x+2*t*F t x ≤ t*x+3 by linarith only [he])
    (next_le ht hx) (by positivity) (by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul
    (mul_le_mul_of_nonneg_left hu (show 0 ≤ 2*t by positivity)) hp
    (abs_nonneg _) (by positivity)) hx.le
  refine (add_le_add h₁ h₂).trans ?_
  linarith only [cost ht hx,mul_pos ht hf,
    mul_pos (mul_pos ht hx) (mul_pos ht hf),mul_nonneg (sq_nonneg (t*x)) (mul_pos ht hf).le]

theorem first_size (ht : 0 < t) (hx : 0 < x) :
    Real.sqrt t*Real.sqrt x * |first t x| ≤ 64 ∧
    Real.sqrt t*Real.sqrt x * (x*|next t x|) ≤ 128 ∧ x*|next t x| ≤ 128 := by
  have hf := correctionSymbol_pos ht hx
  have he : Real.sqrt t*Real.sqrt x ≤ 1+t*x := by
    rw [← Real.sqrt_mul ht.le]
    nlinarith only [Real.sq_sqrt (mul_pos ht hx).le,sq_nonneg (t*x),mul_pos ht hx,
      Real.sqrt_nonneg (t*x)]
  have h₁ := mul_le_mul he (first_le ht hx) (abs_nonneg _) (by positivity)
  have h₂ := mul_le_mul he (next_le ht hx) (by positivity) (by positivity)
  have hp := mul_pos ht hf
  have hq := mul_pos ht hx
  refine ⟨?_,?_,?_⟩ <;> linarith only [next_le ht hx,h₁,h₂,cost ht hx,hp,mul_pos hq hp,
    mul_nonneg (sq_nonneg (t*x)) hp.le]

end Shape
end Critical.LinearFlow.Meter
