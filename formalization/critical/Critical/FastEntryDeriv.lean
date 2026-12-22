import Critical.FastEntry
import Critical.FastRestart

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

variable {A : Hamiltonian} {L R P : ℝ → Op} {C : Op}
    {s q l : ℝ} {e : E₀} {p : ℝ → ℝ}

/-- The diagonal of the reference derivative, with the two
linear pieces displayed separately from the quadratic connector. -/
theorem diagonal_deriv (hp : HasDerivAt p (q+l) s) (h₀ : p s ≠ 0)
    (hr : HasDerivAt R (-(R s*C*R s)) s)
    (hR : Symmetric (R s)) (hC : Symmetric C)
    (hc : C e = (l:ℂ) • e) (he : ‖e‖ = 1) :
    HasDerivAt (fun u => diagonal e (p u) (R u))
      (q + (2*q*(p s)⁻¹*diagonal e (p s) (R s) -
        quadratic C (displacement e (p s) (R s)) (displacement e (p s) (R s)))) s := by
  have hd := (((hp.mul hp).mul (entry_deriv e hr)).sub hp)
  simp only [← sq] at hd
  apply HasDerivAt.congr_deriv hd
  rw [quadratic_eq hR hC hc he]
  simp only [diagonal,entry,ContinuousLinearMap.neg_apply,inner_neg_right,Complex.neg_re]
  field_simp [h₀]
  ring

/-- In a mixed derivative there are exactly two positions for
the marked column and no pure free kinetic term. -/
theorem differential_deriv (hp : HasDerivAt p (q+l) s) (h₀ : p s ≠ 0)
    (hr : HasDerivAt P (-(R s*C*P s)-P s*C*R s) s)
    (hR : Symmetric (R s)) (hP : Symmetric (P s)) (hC : Symmetric C)
    (hc : C e = (l:ℂ) • e) :
    HasDerivAt (fun u => differential e (p u) (P u))
      (2*q*(p s)⁻¹*differential e (p s) (P s) -
        (quadratic C (marked e (p s) (P s)) (displacement e (p s) (R s)) +
         quadratic C (displacement e (p s) (R s)) (marked e (p s) (P s)))) s := by
  have hd := (hp.mul hp).mul (entry_deriv e hr)
  simp only [← sq] at hd
  apply HasDerivAt.congr_deriv hd
  rw [crossed_eq hR hP hC hc]
  simp only [differential,entry,ContinuousLinearMap.sub_apply,ContinuousLinearMap.neg_apply,
    inner_sub_right,inner_neg_right,Complex.sub_re,Complex.neg_re]
  field_simp [h₀]
  ring

theorem physical_deriv (e : E₀) (c : ℝ) (hr : HasDerivAt R C s) :
    HasDerivAt (fun u => diagonal e c (R u)) (differential e c C) s :=
  ((entry_deriv e hr).const_mul (c^2)).sub_const c

end Critical.LinearFlow.Meter

