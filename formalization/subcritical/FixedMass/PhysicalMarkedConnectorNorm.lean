import FixedMass.PhysicalHeatConnector

/-! Weighted endpoint bounds for the same residual connector as the
ordinary hierarchy, with exactly one slot at marked homogeneity. -/

open Filter Function MeasureTheory PAM4D
open scoped FixedMass ENNReal

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def markedAritySpatialScale (r : ℝ) (k : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (r⁻¹^2)*aritySpatialScale r k

theorem markedAritySpatialScale_eq {r : ℝ} (hr : 0 < r) (k : ℕ) :
    markedAritySpatialScale r k = ENNReal.ofReal (r^(2-2*(k:ℤ))) := by
  unfold markedAritySpatialScale aritySpatialScale
  have hInv : r⁻¹^2 = r^(-2:ℝ) := by rw [inv_pow,Real.rpow_neg hr.le,Real.rpow_two]
  rw [← ENNReal.ofReal_mul (sq_nonneg _),hInv,← Real.rpow_add hr,← Real.rpow_intCast]
  congr 2
  push_cast
  ring

theorem exists_physicalResidualConnector_marked_upward {α : ℝ}
    (hα : 0 ≤ α) (hα' : α ≤ 1/4) (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {I : Type} [Fintype I] (i : I) (k : ℕ) {m r : ℝ},
      0 ≤ m → 0 < r → r ≤ 1 → ∀ F : (Option (Option I) → UnitTorus) → ℂ, Measurable F →
      (∀ a z, F (fun j => a+z j) = F z) →
      markedAritySpatialScale r k*endpointAnchoredNorm r p (endpointUpwardSource F (physicalResidualConnector m α (r^2))) ≤
        ENNReal.ofReal C*(markedAritySpatialScale r (k+1)*endpointAnchoredNorm r p F) := by
  obtain ⟨C,hC,h⟩ := exists_physicalResidualConnector_upward hα hα' p
  refine ⟨C,hC,?_⟩
  intro I _ i k m r hm hr hr₁ F hF hFS
  unfold markedAritySpatialScale
  simpa only [mul_assoc,mul_left_comm] using mul_le_mul_left' (h i k hm hr hr₁ F hF hFS) (ENNReal.ofReal (r⁻¹^2))

set_option maxHeartbeats 1500000 in
theorem exists_physicalResidualConnector_marked_binary {α : ℝ}
    (hα : 0 ≤ α) (hα' : α ≤ 1/4) (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {I J : Type} [Fintype I] [Fintype J] (i : I) {k a b : ℕ},
      a+b=k+1 → ∀ {m r : ℝ}, 0 ≤ m → 0 < r → r ≤ 1 →
      ∀ (F : (Option I → UnitTorus) → ℂ) (G : (Option J → UnitTorus) → ℂ),
      Measurable F → Measurable G → (∀ a z, F (fun j => a+z j) = F z) → (∀ a z, G (fun j => a+z j) = G z) →
      (∀ x y, Integrable (fun z : UnitTorus × UnitTorus => F (unoptionEndpoints (x,z.1))*
        physicalResidualConnector m α (r^2) (z.1-z.2)*G (unoptionEndpoints (y,z.2)))) →
      ∀ (leftMarked : Bool),
      let aScale := if leftMarked then markedAritySpatialScale r a else aritySpatialScale r a
      let bScale := if leftMarked then aritySpatialScale r b else markedAritySpatialScale r b
      markedAritySpatialScale r k*endpointAnchoredNorm r p (endpointBinarySource F G (physicalResidualConnector m α (r^2))) ≤
        ENNReal.ofReal C*(aScale*endpointAnchoredNorm r p F)*(bScale*endpointAnchoredNorm r p G) := by
  obtain ⟨C,hC,h⟩ := exists_physicalResidualConnector_binary hα hα' p
  refine ⟨C,hC,?_⟩
  intro I J _ _ i k a b hab m r hm hr hr₁ F G hF hG hFS hGS hI leftMarked aScale bScale
  have h' := mul_le_mul_left' (h i hab hm hr hr₁ F G hF hG hFS hGS hI) (ENNReal.ofReal (r⁻¹^2))
  cases leftMarked <;> simpa only [aScale,bScale,Bool.false_eq_true,if_false,if_true,
    markedAritySpatialScale,mul_assoc,mul_left_comm,mul_comm] using h'

end FixedMass
