import FixedMass.CumulantWeightedTransport
import Mathlib.MeasureTheory.Integral.Prod

/-! The diagonal projection commutes with the actual, fixed-output
Duhamel time integral. -/

open Function MeasureTheory PAM4D
open scoped ENNReal FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem removeCumulantDiagonal_add_integral {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [SFinite μ] {n : ℕ} (t : ℝ)
    (F G : (Fin n → PAMTorus 1) → ℂ) (Y : Ω → (Fin n → PAMTorus 1) → ℂ)
    (hF : Integrable F) (hY : Integrable (uncurry Y) (μ.prod volume))
    (hYx : ∀ x, Integrable (fun s ↦ Y s x) μ)
    (hEq : ∀ x, G x = F x + ∫ s, Y s x ∂μ) :
    ∀ x, removeCumulantDiagonal t G x =
      removeCumulantDiagonal t F x + ∫ s, removeCumulantDiagonal t (Y s) x ∂μ := by
  have hMass : (∫ x,G x) = (∫ x,F x) + ∫ s, (∫ z,Y s z) ∂μ := by
    have hEval : Integrable (fun x ↦ ∫ s,Y s x ∂μ) := hY.integral_prod_right
    simp_rw [hEq]
    rw [integral_add hF hEval,← integral_integral_swap hY]
  have hM : Integrable (fun s ↦ ∫ z,Y s z) μ := hY.integral_prod_left
  intro x
  let D : ℂ := compactDiagonalProfile4 1 t x
  have hI : Integrable (fun s ↦ (∫ z,Y s z)*D) μ := hM.mul_const D
  unfold removeCumulantDiagonal compactDiagonalProjection4
  change G x - (∫ z,G z)*D =
    F x - (∫ z,F z)*D + ∫ s, (Y s x - (∫ z,Y s z)*D) ∂μ
  rw [hEq,hMass,integral_sub (hYx x) hI,integral_mul_const]
  ring

end FixedMass

