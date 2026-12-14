import FixedMass.PhysicalCoupledInsertionMarginal
import FixedMass.PhysicalCoupledCountedLast
import FixedMass.PhysicalCoupledRealInsertion

/-! The nominal physical readout of the globally assembled schedule is
the same readout as the coupled mark-table replay in a count fibre. -/

open Function MeasureTheory PAM4D Set
open scoped BigOperators ContinuousMap FixedMass InnerProductSpace

namespace FixedMass
noncomputable section

local instance physicalCoupledCountedRealInsertion_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000 in
theorem physicalClampedScheduleInsertion_eq_localized_history
    {J : Type*} {n : ℕ} {B : ℝ} (hB : 0 ≤ B) (strength ε counterterm m : ℝ) (hm : 0 < m)
    (q : Fin (n+1) → ScreeningRadius) (σ g : ℝ) (s : Finset J) (f : J → UnitTorusL2)
    (ξ d : C(UnitTorus, ℂ)) (v : ℝ) (x : UnitTorus) (w : Fin (n+1) → UnitTorusCandidate)
    (ss : List (ScreeningStep ℝ)) (last : ScreeningStep ℝ) :
    let tail := screeningProductSteps (Ω := C(UnitTorus, ℂ)) (q ∘ Fin.castSucc)
    let p : C(UnitTorus, ℂ) × (Fin n → UnitTorusCandidate) := (ξ+(v : ℂ) • d,fun i ↦ w i.castSucc)
    List.Forall₂ (fun a b ↦ a.radius = b.radius ∧ (a.candidates v).sameEntries (b.candidates p)) ss tail →
    last.radius = q (Fin.last n) →
    (last.candidates v).sameEntries (w (Fin.last n)) →
    let U := localizedGaussianScreeningInitial hB strength ε counterterm ξ d
    let V := physicalScreeningPath m hm U ss
    physicalClampedScheduleInsertion hB strength ε counterterm m hm q σ g s f x (ξ+(v : ℂ) • d,w) =
      physicalCandidateOnlyInsertionObservable m hm last.radius V σ g s f ((v,x),last.candidates v) := by
  intro tail p hSteps hRadius hLast U V
  let U₀ := clampedScreeningInitial hB strength ε counterterm
    (id : C(UnitTorus, ℂ) → C(UnitTorus, ℂ)) measurable_id
  let V₀ := physicalScreeningOnProduct m hm U₀ (q ∘ Fin.castSucc)
  have hField (y : UnitTorus) : V.value (v,y) = V₀.value (p,y) := by
    dsimp only [V₀]
    rw [physicalScreeningOnProduct_eq_path]
    exact physicalScreeningPath_eq_of_forall₂_sameEntries m hm U (U₀.pullback Prod.fst measurable_fst)
      v p ss tail hSteps (fun _ ↦ rfl) y
  have hEq := physicalCandidateOnlyInsertionObservable_eq_of_sameEntries m hm (q (Fin.last n))
    V V₀ σ g s f v p x (last.candidates v) (w (Fin.last n)) hLast hField
  unfold physicalClampedScheduleInsertion
  rw [hRadius]
  exact hEq.symm

end
end FixedMass
