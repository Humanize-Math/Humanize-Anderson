import FixedMass.PhysicalReferenceEnergyEnvelope
import FixedMass.PhysicalCoupledInsertionMarginal

/-! The reference resolvent solution uses only the original full
configuration and is independent of the inserted point. -/

open Function MeasureTheory PAM4D Set
open scoped BigOperators ContinuousMap FixedMass InnerProductSpace

namespace FixedMass
noncomputable section

local instance physicalCoupledReferenceVector_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def physicalClampedScheduleCandidateOnlyOperator {n : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (strength ε counterterm m : ℝ) (hm : 0 < m) (q : Fin (n+1) → ScreeningRadius)
    (p : C(UnitTorus, ℂ) × (Fin (n+1) → UnitTorusCandidate)) : UnitTorusOperator :=
  let U := clampedScreeningInitial hB strength ε counterterm id measurable_id
  let V := physicalScreeningOnProduct m hm U (q ∘ Fin.castSucc)
  (physicalCandidateOnlyScreening m hm (q (Fin.last n)) V).operator
    ((p.1,fun i ↦ p.2 i.castSucc),p.2 (Fin.last n))

def physicalClampedScheduleReferenceVector {n : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (strength ε counterterm m : ℝ) (hm : 0 < m) (q : Fin (n+1) → ScreeningRadius)
    (σ : ℝ) (f : UnitTorusL2) (p : C(UnitTorus, ℂ) × (Fin (n+1) → UnitTorusCandidate)) : UnitTorusL2 :=
  terminalShiftedInverse m hm σ (physicalClampedScheduleCandidateOnlyOperator hB strength ε counterterm m hm q p) f

theorem measurable_physicalClampedScheduleReferenceVector {n : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (strength ε counterterm m : ℝ) (hm : 0 < m) (q : Fin (n+1) → ScreeningRadius)
    (σ : ℝ) (f : UnitTorusL2) :
    Measurable (physicalClampedScheduleReferenceVector hB strength ε counterterm m hm q σ f) := by
  let U := clampedScreeningInitial hB strength ε counterterm (id : C(UnitTorus, ℂ) → C(UnitTorus, ℂ))
    measurable_id
  let V := physicalScreeningOnProduct m hm U (q ∘ Fin.castSucc)
  let A := physicalCandidateOnlyScreening m hm (q (Fin.last n)) V
  let e (p : C(UnitTorus, ℂ) × (Fin (n+1) → UnitTorusCandidate)) :=
    ((p.1,fun i : Fin n ↦ p.2 i.castSucc),p.2 (Fin.last n))
  have he : Measurable e :=
    (measurable_fst.prodMk (measurable_pi_lambda _ fun i ↦
      (measurable_pi_apply i.castSucc).comp measurable_snd)).prodMk
      ((measurable_pi_apply (Fin.last n)).comp measurable_snd)
  exact ((measurable_terminalShiftedInverse_of_apply m hm σ A.operator A.bound_nonneg
    A.operator_norm_le A.operator_measurable).apply_continuousLinearMap f).comp he

theorem norm_physicalClampedScheduleReferenceVector_le {n : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (strength ε counterterm m : ℝ) (hm : 0 < m) (q : Fin (n+1) → ScreeningRadius)
    {σ : ℝ} (hσ : 0 < σ) (f : UnitTorusL2) (p : C(UnitTorus, ℂ) × (Fin (n+1) → UnitTorusCandidate)) :
    ‖physicalClampedScheduleReferenceVector hB strength ε counterterm m hm q σ f p‖ ≤ σ⁻¹*‖f‖ := by
  let U := clampedScreeningInitial hB strength ε counterterm (id : C(UnitTorus, ℂ) → C(UnitTorus, ℂ))
    measurable_id
  let V := physicalScreeningOnProduct m hm U (q ∘ Fin.castSucc)
  let A := physicalCandidateOnlyScreening m hm (q (Fin.last n)) V
  let e := ((p.1,fun i : Fin n ↦ p.2 i.castSucc),p.2 (Fin.last n))
  let R := terminalShiftedInverse m hm σ (A.operator e)
  exact (R.le_opNorm f).trans (mul_le_mul_of_nonneg_right
    (norm_terminalShiftedInverse_le_absorption m hm hσ (A.operator e)
      (A.operator_inner_symmetric e)) (norm_nonneg _))

end
end FixedMass
