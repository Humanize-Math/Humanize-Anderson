import FixedMass.PhysicalCoupledReferenceVector
import FixedMass.PhysicalCoupledCountedLast
import FixedMass.PhysicalLocalizedActivationScore

/-! The reference resolvent solution in a count fibre is the original
full reference solution after the exact deterministic replay. -/

open Function MeasureTheory PAM4D Set
open scoped BigOperators ContinuousMap FixedMass InnerProductSpace

namespace FixedMass
noncomputable section

local instance physicalCoupledReferenceReplay_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000 in
theorem physicalClampedScheduleCandidateOnlyOperator_eq_localized_history
    {n : ℕ} {B : ℝ} (hB : 0 ≤ B) (strength ε counterterm m : ℝ) (hm : 0 < m)
    (q : Fin (n+1) → ScreeningRadius) (ξ d : C(UnitTorus, ℂ)) (v : ℝ)
    (w : Fin (n+1) → UnitTorusCandidate) (ss : List (ScreeningStep ℝ)) (last : ScreeningStep ℝ) :
    let tail := screeningProductSteps (Ω := C(UnitTorus, ℂ)) (q ∘ Fin.castSucc)
    let p : C(UnitTorus, ℂ) × (Fin n → UnitTorusCandidate) := (ξ+(v : ℂ) • d,fun i ↦ w i.castSucc)
    List.Forall₂ (fun a b ↦ a.radius = b.radius ∧ (a.candidates v).sameEntries (b.candidates p)) ss tail →
    last.radius = q (Fin.last n) →
    (last.candidates v).sameEntries (w (Fin.last n)) →
    let U := localizedGaussianScreeningInitial hB strength ε counterterm ξ d
    let V := physicalScreeningPath m hm U ss
    physicalClampedScheduleCandidateOnlyOperator hB strength ε counterterm m hm q (ξ+(v : ℂ) • d,w) =
      (physicalCandidateOnlyScreening m hm last.radius V).operator (v,last.candidates v) := by
  intro tail p hSteps hRadius hLast U V
  let U₀ := clampedScreeningInitial hB strength ε counterterm
    (id : C(UnitTorus, ℂ) → C(UnitTorus, ℂ)) measurable_id
  let V₀ := physicalScreeningOnProduct m hm U₀ (q ∘ Fin.castSucc)
  have hField (y : UnitTorus) : V.value (v,y) = V₀.value (p,y) := by
    dsimp only [V₀]
    rw [physicalScreeningOnProduct_eq_path]
    exact physicalScreeningPath_eq_of_forall₂_sameEntries m hm U (U₀.pullback Prod.fst measurable_fst)
      v p ss tail hSteps (fun _ ↦ rfl) y
  have hOp := physicalCandidateOnlyScreening_operator_eq_of_sameEntries m hm (q (Fin.last n))
    V V₀ v p (last.candidates v) (w (Fin.last n)) hLast hField
  unfold physicalClampedScheduleCandidateOnlyOperator
  rw [hRadius]
  exact hOp.symm

end
end FixedMass
