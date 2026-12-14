import FixedMass.PhysicalMarkedDiagonalBinary
import FixedMass.PhysicalCovarianceAnchor
import FixedMass.PhysicalBinaryCumulant

/-! The two leading channels of the actual mixed covariance generator.
The marked singleton is on the left in the first channel and on the
right in the second channel. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance (priority := 2000) markedMixedLeadingFinDecEq : DecidableEq (Fin 2) := Classical.decEq _

def markedMixedExteriorLeft :=
  binaryExteriorEquiv (0:Fin 2) (S := ∅) (Finset.empty_subset (hierarchyRemaining (0:Fin 2)))

def markedMixedExteriorRight :=
  binaryExteriorEquiv (0:Fin 2) (S := hierarchyRemaining (0:Fin 2)) (Finset.Subset.rfl)

theorem physicalMarkedMixedLeadingLeft_eq {m α τ : ℝ} (hα : 0 < α) (hα' : α < 1/2) (hτ : 0 < τ)
    (b j : ℂ) (z : Fin 3 → UnitTorus) :
    let t := α*τ
    let F (u : Option (Option ({k : Fin 2 // k ∈ (∅ : Finset (Fin 2))} × Bool)) → UnitTorus) :=
      j*wilsonFullHeatDiagonal t u
    let G (u : Option (Option ({k : Fin 2 // k ∈ hierarchyRemaining (0:Fin 2) \ ∅} × Bool)) → UnitTorus) :=
      b*wilsonFullHeatDiagonal t u
    endpointBinarySource F G (physicalResidualConnector m α τ)
        ((Fin.cons (α := fun _ => UnitTorus) 0 z ∘ coarseCovarianceOrder) ∘ markedMixedExteriorLeft) =
      (Real.exp (-(m*τ)) : ℂ)*(b*j)*
        compactRelativeMeasureSmoothing4 1 t (physicalMarkedMixedRawDerivative τ true false) (fun _ => 1) z := by
  intro t F G
  let e := markedMixedExteriorLeft.trans coarseCovarianceOrder
  letI : Unique (Option ({k : Fin 2 // k ∈ (∅ : Finset (Fin 2))} × Bool)) :=
    ⟨⟨none⟩,fun k => by rcases k with _ | ⟨k,_⟩; rfl; exact (Finset.not_mem_empty _ k.2).elim⟩
  have hIso : e (.inl default) = physicalMarkedMixedIsolatedEndpoint true false := rfl
  calc
    _ = physicalMarkedDiagonalAttachment m α τ b j true false z :=
      physicalMarkedDiagonalAttachment_eq_leftBinary e m α τ b j true false hIso z
    _ = _ := physicalMarkedDiagonalAttachment_eq_treeDerivative hα hα' hτ b j true false z

set_option maxHeartbeats 1300000 in
theorem physicalMarkedMixedLeadingRight_eq {m α τ : ℝ} (hα : 0 < α) (hα' : α < 1/2) (hτ : 0 < τ)
    (b j : ℂ) (z : Fin 3 → UnitTorus) :
    let t := α*τ
    let F (u : Option (Option ({k : Fin 2 // k ∈ hierarchyRemaining (0:Fin 2)} × Bool)) → UnitTorus) :=
      b*wilsonFullHeatDiagonal t u
    let G (u : Option (Option ({k : Fin 2 // k ∈ hierarchyRemaining (0:Fin 2) \
      hierarchyRemaining (0:Fin 2)} × Bool)) → UnitTorus) := j*wilsonFullHeatDiagonal t u
    endpointBinarySource F G (physicalResidualConnector m α τ)
        ((Fin.cons (α := fun _ => UnitTorus) 0 z ∘ coarseCovarianceOrder) ∘ markedMixedExteriorRight) =
      (Real.exp (-(m*τ)) : ℂ)*(b*j)*
        compactRelativeMeasureSmoothing4 1 t (physicalMarkedMixedRawDerivative τ true true) (fun _ => 1) z := by
  intro t F G
  let e := markedMixedExteriorRight.trans coarseCovarianceOrder
  letI : Unique (Option ({k : Fin 2 // k ∈ hierarchyRemaining (0:Fin 2) \ hierarchyRemaining (0:Fin 2)} × Bool)) :=
    ⟨⟨none⟩,fun k => by
      rcases k with _ | ⟨k,_⟩
      · rfl
      · exact ((Finset.mem_sdiff.mp k.2).2 (Finset.mem_sdiff.mp k.2).1).elim⟩
  have hIso : e (.inr default) = physicalMarkedMixedIsolatedEndpoint true true := rfl
  calc
    _ = physicalMarkedDiagonalAttachment m α τ b j true true z :=
      physicalMarkedDiagonalAttachment_eq_rightBinary e m α τ b j true true hIso z
    _ = _ := physicalMarkedDiagonalAttachment_eq_treeDerivative hα hα' hτ b j true true z

end FixedMass
