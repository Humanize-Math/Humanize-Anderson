import FixedMass.PhysicalCumulantTransport

/-! Quadratic gain for the projected even jump after exact heat
transport, at both the ordinary covariance and mean scales. -/

open Filter Function MeasureTheory PAM4D
open scoped ENNReal FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000 in
theorem projectedCumulant_scaleTransport_of_exact {α : ℝ} (hα : 0 < α) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r R M : ℝ} (hr : 0 < r) (hrR : r < R)
      (p : ℤ) (F G : (Fin n → UnitTorus) → ℂ),
      Measurable F → (∀ z, ‖F z‖ ≤ M) → (∀ z, F (-z) = F z) →
      G = compactRelativeSmoothing4 1 (α*(R^2-r^2)) F →
      scaledCumulantNorm p R (removeCumulantDiagonal (α*R^2) G) ≤
        (C*(r/R)^2)*(R/r)^p*scaledCumulantNorm p r (removeCumulantDiagonal (α*r^2) F) := by
  obtain ⟨C,hC,h⟩ := scaledCumulantNorm_even_heatTransport (n := n) (L := 1) hα
  refine ⟨C,hC,?_⟩
  intro r R M hr hrR p F G hF hB hEven hG
  let d := α*(R^2-r^2)
  let t := α*r^2
  have hd : 0 < d := mul_pos hα (sub_pos.mpr (pow_lt_pow_left₀ hrR hr.le (by decide)))
  have ht : 0 < t := mul_pos hα (sq_pos_of_pos hr)
  have htR : α*R^2 = d+t := by dsimp only [d,t]; ring
  have hFI : Integrable F := (integrable_const M).mono' hF.aestronglyMeasurable (.of_forall hB)
  have hP : Integrable (compactDiagonalProjection4 1 t F) :=
    (compactDiagonalProfile4_integrable_mass (n := n) 1 ht).1.ofReal.const_mul (∫ x, F x)
  let E := removeCumulantDiagonal t F
  have hE : Measurable E := hF.sub ((Complex.continuous_ofReal.measurable.comp
    (compactDiagonalProfile4_measurable 1 t)).const_mul (∫ x, F x))
  have hEEven (x : Fin n → UnitTorus) : E (-x) = E x := by
    simp only [E,removeCumulantDiagonal,compactDiagonalProjection4,hEven,compactDiagonalProfile4_unit_even]
  rw [hG,htR,removeCumulantDiagonal_resmooth hd ht F hF hB]
  exact h hr hrR p E (hFI.sub hP) hE hEEven (removeCumulantDiagonal_mass_zero ht hFI)

end FixedMass

