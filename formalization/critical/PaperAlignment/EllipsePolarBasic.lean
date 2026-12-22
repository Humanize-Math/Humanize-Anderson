import PAM4D.Localization
import Mathlib.Algebra.BigOperators.Fin

/-! The squared Euclidean radius and the proportion on the first plane. -/
noncomputable section
namespace Critical.Shape.Ellipse
open MeasureTheory Set PAM4D
open scoped ENNReal
set_option maxHeartbeats 550000
local notation "X" => PAM4D.Coordinates 4
local notation "Y" => PAM4D.Coordinates 2

def square (x : X) : ℝ := ∑ i, (x i)^2

def fraction (x : X) : ℝ := ((x 0)^2 + (x 1)^2) / square x

def Radial (f : X → ℝ) : Prop := ∀ x y, square x = square y → f x = f y

theorem square_split (x : X) :
    square x = ((x 0)^2 + (x 1)^2) + ((x 2)^2 + (x 3)^2) := by
  simp [square, Fin.sum_univ_succ, add_assoc]

theorem fraction_mem (x : X) : fraction x ∈ Icc (0:ℝ) 1 := by
  rw [fraction,square_split]
  constructor
  · positivity
  exact div_le_one_of_le₀ (le_add_of_nonneg_right (by positivity)) (by positivity)

end Critical.Shape.Ellipse
end
