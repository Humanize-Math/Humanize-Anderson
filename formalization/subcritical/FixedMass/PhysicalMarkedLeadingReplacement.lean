import FixedMass.PhysicalMarkedBinaryReplacement
import FixedMass.PhysicalMarkedDiagonalBinary

/-! In both marked orientations the leading replacement separates as
the full covariance times the projected marked mean, together with
the projected covariance times the diagonal marked mean. -/

open Function MeasureTheory PAM4D
open scoped FixedMass ENNReal

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1500000 in
theorem exists_markedLeadingBinaryReplacement_left_le {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1/4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {I J : Type} [Fintype I] [Fintype J] (j : J) {m r : ℝ},
      0 ≤ m → ∀ (hr : 0 < r), r ≤ 1 →
      ∀ (F F₀ : (Option I → UnitTorus) → ℂ) (G G₀ : (Option J → UnitTorus) → ℂ),
      Continuous F → Continuous F₀ → Continuous G → Continuous G₀ →
      (∀ a z, F (fun q => a+z q) = F z) → (∀ a z, F₀ (fun q => a+z q) = F₀ z) →
      (∀ a z, G (fun q => a+z q) = G z) → (∀ a z, G₀ (fun q => a+z q) = G₀ z) →
      ∀ (e : I ⊕ J ≃ Fin 4),
      let H := physicalResidualConnector m α (r^2)
      let D (z : I ⊕ J → UnitTorus) := endpointBinarySource F G H z-endpointBinarySource F₀ G₀ H z
      ENNReal.ofReal (scaledCumulantNorm (-2) r (fun z => D (Fin.cons 0 z ∘ e))) ≤
        ENNReal.ofReal C*(endpointAnchoredNorm r 8 G*endpointAnchoredNorm r 8 (F-F₀)+
          endpointAnchoredNorm r 8 (G-G₀)*endpointAnchoredNorm r 8 F₀) := by
  obtain ⟨C,hC,h⟩ := exists_markedTwoSlot_binaryReplacement_le hα hα'
  refine ⟨C,hC,?_⟩
  intro I J _ _ j m r hm hr hr₁ F F₀ G G₀ hF hF₀ hG hG₀ hFS hF₀S hGS hG₀S e H D
  let e' := (Equiv.sumComm J I).trans e
  have hH (u : UnitTorus) : H (-u) = H u := by
    dsimp only [H,physicalResidualConnector]
    rw [compactTorusHeat4_even]
  have hEq : (fun z : Fin 3 → UnitTorus => D (Fin.cons 0 z ∘ e)) =
      fun z => endpointBinarySource G F H (Fin.cons 0 z ∘ e') -
        endpointBinarySource G₀ F₀ H (Fin.cons 0 z ∘ e') := by
    funext z
    unfold D
    rw [endpointBinarySource_swap_even F G H hH,endpointBinarySource_swap_even F₀ G₀ H hH]
    rfl
  rw [hEq]
  exact h j hm hr hr₁ G G₀ F F₀ hG hG₀ hF hF₀ hGS hG₀S hFS hF₀S e'

end FixedMass
