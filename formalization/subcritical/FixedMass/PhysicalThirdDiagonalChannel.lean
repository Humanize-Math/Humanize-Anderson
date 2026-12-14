import FixedMass.PhysicalGeneratorSplit
import FixedMass.PhysicalThirdTreeFlow
import PAM4D.TaggedThirdWilsonPlacement

/-! The six covariance-diagonal binary terms in the actual order-three
generator are the derivative of the free third tree. -/

open Function MeasureTheory PAM4D
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem binaryExteriorEquiv_coe_eq_wilson {I : Type} [Fintype I] (i : I)
    {S : Finset I} (h : S ⊆ hierarchyRemaining i) :
    ⇑(binaryExteriorEquiv i h) = ⇑(wilsonBinaryExteriorIndex i S h) := by
  funext x
  rcases x with (_ | ⟨j,b⟩) | (_ | ⟨j,b⟩) <;> rfl

theorem taggedWilsonCovarianceDiagonal4_eq_full {I : Type} [Fintype I]
    (e : Fin 4 ≃ I) (t : ℝ) (b : ℂ) :
    taggedWilsonCovarianceDiagonal4 (L := 1) e t b =
      fun z ↦ b*wilsonFullHeatDiagonal t z := by
  funext z
  rw [taggedWilsonCovarianceDiagonal4_heat_product]
  unfold wilsonFullHeatDiagonal
  simp only [integral_complex_ofReal,Complex.ofReal_prod]

def thirdBinaryDaughterEndpointOrder {S : Finset (Fin 3)} (hS : S.card = 1) :
    Fin 4 ≃ Option (WilsonBlockExterior S) := by
  refine ((Fintype.equivFin _).trans (finCongr ?_)).symm
  simp only [WilsonBlockExterior,WilsonBlockSlot,Fintype.card_option,Fintype.card_prod,
    Fintype.card_bool,Fintype.card_coe,hS]

local instance (priority := 2000) thirdDiagonalFinDecEq : DecidableEq (Fin 3) := Classical.decEq _

set_option maxHeartbeats 1300000 in
theorem physicalThirdDiagonalBinary_eq_treeDerivative {α r : ℝ} (hα : 0 < α)
    (hα' : α < 1 / 2) (hr : 0 < r) (m : ℝ) (b : ℂ) (z : Fin 5 → UnitTorus) :
    let t := α*r^2
    let x := Fin.cons (α := fun _ ↦ UnitTorus) 0 z ∘ taggedThirdCompleteEndpointOrder4.symm
    (∑ q : Fin 3, ∑ S : WilsonEndpointSplit q, if S.1.card = 1 then
      endpointBinarySource (fun y ↦ b*wilsonFullHeatDiagonal t y)
        (fun y ↦ b*wilsonFullHeatDiagonal t y) (physicalResidualConnector m α (r^2))
        (x ∘ binaryExteriorEquiv q (Finset.mem_powerset.mp S.2)) else 0) =
      (Real.exp (-(m*r^2)) : ℂ)*b^2*physicalThirdTreeDerivativeAtHeat t (r^2) z := by
  intro t x
  let left (q : Fin 3) (S : {B : WilsonEndpointSplit q // B.1.card = 1}) :=
    thirdBinaryDaughterEndpointOrder S.2
  let right (q : Fin 3) (S : {B : WilsonEndpointSplit q // B.1.card = 1}) :
      Fin 4 ≃ Option (WilsonBlockExterior (hierarchyRemaining q \ S.1.1)) := by
    apply thirdBinaryDaughterEndpointOrder
    have hCard : (hierarchyRemaining q \ S.1.1).card + S.1.1.card = 2 := by
      have h := Finset.card_sdiff_add_card_eq_card (Finset.mem_powerset.mp S.1.2)
      simp only [hierarchyRemaining,Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ,Fintype.card_fin] at h
      exact h
    exact Nat.add_right_cancel (hCard.trans (by rw [S.2]))
  have h := taggedThirdWilsonDiagonal22_sum_eq_rawDerivative (L := 1) hα hα' hr (fun _ ↦ (m : ℂ)) z
    (fun _ _ ↦ b) (fun _ _ ↦ b) left right
  have hConnect : taggedMixed22Head4 α r (m : ℂ) = physicalResidualConnector m α (r^2) :=
    (funext (physicalResidualConnector_eq_tagged m α r)).symm
  simp only [taggedWilsonCovarianceDiagonal4_eq_full,hConnect,dite_eq_ite] at h
  dsimp only [t,x]
  simp_rw [binaryExteriorEquiv_coe_eq_wilson]
  refine Eq.trans ?_ (h.trans ?_)
  · apply Finset.sum_congr rfl
    intro q hq
    apply Finset.sum_congr rfl
    intro S hS
    by_cases hCard : S.1.card = 1
    · simp only [if_pos hCard,dif_pos hCard]
    · simp only [if_neg hCard,dif_neg hCard]
  have he : Complex.exp (-(m : ℂ)*(r^2 : ℝ)) = (Real.exp (-(m*r^2)) : ℂ) := by
    rw [Complex.ofReal_exp,Complex.ofReal_neg,Complex.ofReal_mul,neg_mul]
  simp only [he,physicalThirdTreeDerivativeAtHeat,Fintype.sum_bool,Finset.mul_sum,mul_add]
  apply Finset.sum_congr rfl
  intro q hq
  ring

end FixedMass
