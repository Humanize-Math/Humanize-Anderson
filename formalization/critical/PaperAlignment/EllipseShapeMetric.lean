import PaperAlignment.EllipseShapeRadial

/-! The two scalar functions on the angular coordinate induced by S. -/

noncomputable section
namespace Critical.Shape.Ellipse
open PAM4D FixedMass MeasureTheory Set TwoLoop.Return
open scoped Matrix
local notation "X" => Coordinates 4
set_option maxHeartbeats 650000

variable {a t : ℝ} {x : X}

def lengthFactor (a t : ℝ) : ℝ := a^2*t + (a⁻¹)^2*(1-t)

theorem lengthFactor_pos (ha : 0 < a) (ht : t ∈ Icc (0:ℝ) 1) : 0 < lengthFactor a t := by
  unfold lengthFactor
  rcases ht.1.eq_or_lt with h|h
  · rw [← h]
    simp only [mul_zero,sub_zero,mul_one,zero_add]
    positivity
  exact add_pos_of_pos_of_nonneg (by positivity)
    (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr ht.2))

theorem log_factor_cont (ha : 0 < a) :
    ContinuousOn (fun t => Real.log (lengthFactor a t)) (Icc (0:ℝ) 1) :=
  ContinuousOn.log (by unfold lengthFactor;fun_prop) (fun _ ht => (lengthFactor_pos ha ht).ne')

theorem ratio_factor_cont (ha : 0 < a) :
    ContinuousOn (fun t => a^2*t / lengthFactor a t) (Icc (0:ℝ) 1) :=
  ContinuousOn.div (by fun_prop) (by unfold lengthFactor;fun_prop)
    (fun _ ht => (lengthFactor_pos ha ht).ne')

theorem stretched_square (a : ℝ) (x : X) :
    square (stretch a x) = a^2*((x 0)^2+(x 1)^2) + (a⁻¹)^2*((x 2)^2+(x 3)^2) := by
  rw [square_split]
  have h₃ : ¬ (3:Fin 4).val < 2 := by decide
  norm_num [stretch_apply,weights,h₃]
  ring

theorem stretch_length (a : ℝ) (hx : x ≠ 0) :
    square (stretch a x) = lengthFactor a (fraction x) * square x := by
  have hn := (square_pos_of_ne hx).ne'
  rw [stretched_square,lengthFactor,fraction]
  rw [add_mul,mul_assoc,div_mul_cancel₀ _ hn,mul_assoc _ (1-_),sub_mul,one_mul,
    div_mul_cancel₀ _ hn,square_split]
  ring

theorem log_diff (ha : 0 < a) (hx : x ≠ 0) :
    Real.log (Real.sqrt (square (stretch a x))) - Real.log (Real.sqrt (square x)) =
    (1/2)*Real.log (lengthFactor a (fraction x)) := by
  have hp := lengthFactor_pos ha (fraction_mem x)
  have hn := square_pos_of_ne hx
  rw [stretch_length a hx,Real.log_sqrt (mul_pos hp hn).le,
    Real.log_mul hp.ne' hn.ne',Real.log_sqrt hn.le]
  ring

theorem fraction_stretch (a : ℝ) (x : X) :
    fraction (stretch a x) = a^2*fraction x/lengthFactor a (fraction x) := by
  by_cases hx : x = 0
  · simp [hx,fraction]
  have htop : (stretch a x 0)^2 + (stretch a x 1)^2 = a^2*((x 0)^2+(x 1)^2) := by
    norm_num [stretch_apply,weights]
    ring
  rw [fraction,htop,stretch_length a hx,mul_comm (lengthFactor a (fraction x)),← div_div,
    mul_div_assoc]
  rfl

end Critical.Shape.Ellipse
end
