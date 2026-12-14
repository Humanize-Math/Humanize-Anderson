import FixedMass.PhysicalCoupledResidualInsertion
import FixedMass.PhysicalCoupledReferenceVector
import FixedMass.PhysicalCoupledRareIndependence
import FixedMass.PhysicalCandidateLastIntensity
import FixedMass.PhysicalTerminalConstantCovariance
import FixedMass.PoissonRealEnvelope

/-! The scalar envelope of the coupled Poisson contour is evaluated
on the actual original and replaced screened schedules. -/

open Function MeasureTheory PAM4D Set
open scoped BigOperators ContinuousMap FixedMass InnerProductSpace NNReal

namespace FixedMass
noncomputable section

local instance physicalCoupledResidualEnvelope_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def physicalResidualOriginalSample {n : ℕ} (d : C(UnitTorus, ℂ)) (p : PhysicalResidualScheduleInput n) :
    C(UnitTorus, ℂ) × (Fin n → UnitTorusCandidate) :=
  (p.1.1.1+(p.1.2 : ℂ) • d,physicalRawOriginalSchedule p.2.1)

def physicalResidualReplacementSample {n : ℕ}
    (d : C(UnitTorus, ℂ)) (A : Set UnitTorus) (S : Fin n → Set UnitTorus) (p : PhysicalResidualScheduleInput n) :
    C(UnitTorus, ℂ) × (Fin n → UnitTorusCandidate) :=
  (p.1.1.2+(p.1.2 : ℂ) • d,physicalRawReplacementSchedule A S p.2)

theorem measurable_physicalResidualOriginalSample {n : ℕ} (d : C(UnitTorus, ℂ)) :
    Measurable (physicalResidualOriginalSample (n := n) d) := by
  have hD : Measurable (fun p : PhysicalResidualScheduleInput n ↦ (p.1.2 : ℂ) • d) :=
    (Complex.continuous_ofReal.measurable.comp measurable_fst.snd).smul measurable_const
  have hW : Measurable (physicalRawOriginalSchedule (n := n)) :=
    (measurePreserving_physicalRawOriginalSchedule (fun _ : Fin n ↦ 0)).measurable
  exact (measurable_fst.fst.fst.add hD).prodMk (hW.comp measurable_snd.fst)

theorem measurable_physicalResidualReplacementSample {n : ℕ}
    (d : C(UnitTorus, ℂ)) (A : Set UnitTorus) (S : Fin n → Set UnitTorus)
    (hA : MeasurableSet A) (hS : ∀ i, MeasurableSet (S i)) :
    Measurable (physicalResidualReplacementSample d A S) := by
  have hD : Measurable (fun p : PhysicalResidualScheduleInput n ↦ (p.1.2 : ℂ) • d) :=
    (Complex.continuous_ofReal.measurable.comp measurable_fst.snd).smul measurable_const
  exact (measurable_fst.fst.snd.add hD).prodMk
    ((measurable_physicalRawReplacementSchedule A S hA hS).comp measurable_snd)

def physicalResidualReferenceEnergy {J : Type*} {n : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (strength ε counterterm m : ℝ) (hm : 0 < m) (q : Fin (n+1) → ScreeningRadius)
    (σ : ℝ) (j : Finset J) (f : J → UnitTorusL2) (d : C(UnitTorus, ℂ))
    (E : Set UnitTorus) (hE : MeasurableSet E) (p : PhysicalResidualScheduleInput (n+1)) : ℝ :=
  ∑ i ∈ j, localResolventEnergy E hE (q (Fin.last n)).radius
    (terminalShiftedInverse m hm σ (physicalClampedScheduleCandidateOnlyOperator hB strength ε counterterm m hm q
      (physicalResidualOriginalSample d p))) (f i)

theorem measurable_physicalResidualReferenceEnergy {J : Type*} {n : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (strength ε counterterm m : ℝ) (hm : 0 < m) (q : Fin (n+1) → ScreeningRadius)
    (σ : ℝ) (j : Finset J) (f : J → UnitTorusL2) (d : C(UnitTorus, ℂ))
    (E : Set UnitTorus) (hE : MeasurableSet E) :
    Measurable (physicalResidualReferenceEnergy hB strength ε counterterm m hm q σ j f d E hE) :=
  Finset.measurable_sum _ fun i _ ↦ measurable_localResolventEnergy_of_apply E hE (q (Fin.last n)).radius
    (fun p ↦ terminalShiftedInverse m hm σ (physicalClampedScheduleCandidateOnlyOperator hB strength ε counterterm m hm q
      (physicalResidualOriginalSample d p))) (f i)
    ((measurable_physicalClampedScheduleReferenceVector hB strength ε counterterm m hm q σ (f i)).comp
      (measurable_physicalResidualOriginalSample d))

theorem physicalResidualReferenceEnergy_bounds {J : Type*} {n : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (strength ε counterterm m : ℝ) (hm : 0 < m) (q : Fin (n+1) → ScreeningRadius)
    {σ : ℝ} (hσ : 0 < σ) (j : Finset J) (f : J → UnitTorusL2) (d : C(UnitTorus, ℂ))
    (E : Set UnitTorus) (hE : MeasurableSet E) (p : PhysicalResidualScheduleInput (n+1)) :
    0 ≤ physicalResidualReferenceEnergy hB strength ε counterterm m hm q σ j f d E hE p ∧
      physicalResidualReferenceEnergy hB strength ε counterterm m hm q σ j f d E hE p ≤
        ((σ^2)⁻¹+(q (Fin.last n)).radius^4)*(∑ i ∈ j, ‖f i‖^2) := by
  let U := clampedScreeningInitial hB strength ε counterterm
    (id : C(UnitTorus, ℂ) → C(UnitTorus, ℂ)) measurable_id
  let V := physicalScreeningOnProduct m hm U (q ∘ Fin.castSucc)
  let W := physicalCandidateOnlyScreening m hm (q (Fin.last n)) V
  let w := physicalResidualOriginalSample d p
  let a := ((w.1,fun i : Fin n ↦ w.2 i.castSucc),w.2 (Fin.last n))
  unfold physicalResidualReferenceEnergy
  constructor
  · exact Finset.sum_nonneg fun _ _ ↦ by unfold localResolventEnergy; positivity
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ localResolventEnergy_terminalShiftedInverse_le m hm hσ
      (W.operator a) (W.operator_inner_symmetric a) E hE (q (Fin.last n)).radius (f i)

def physicalResidualInsertedRare {n : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (strength ε counterterm m : ℝ) (hm : 0 < m) (q : Fin (n+1) → ScreeningRadius)
    (d : C(UnitTorus, ℂ)) (A : Set UnitTorus) (S : Fin (n+1) → Set UnitTorus)
    (x : UnitTorus) : Set (PhysicalResidualScheduleInput (n+1)) :=
  {p | let w := physicalResidualReplacementSample d A S p
       physicalClampedScheduleEnergy hB strength ε counterterm m hm (q ∘ Fin.castSucc) (q (Fin.last n)) x
          (w.1,fun i ↦ w.2 i.castSucc) < 5*(q (Fin.last n)).delta}

theorem measurableSet_physicalResidualInsertedRare {n : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (strength ε counterterm m : ℝ) (hm : 0 < m) (q : Fin (n+1) → ScreeningRadius)
    (d : C(UnitTorus, ℂ)) (A : Set UnitTorus) (S : Fin (n+1) → Set UnitTorus)
    (hA : MeasurableSet A) (hS : ∀ i, MeasurableSet (S i)) (x : UnitTorus) :
    MeasurableSet (physicalResidualInsertedRare hB strength ε counterterm m hm q d A S x) := by
  have hSample := measurable_physicalResidualReplacementSample d A S hA hS
  have hArray : Measurable (fun p : PhysicalResidualScheduleInput (n+1) ↦
      fun i : Fin n ↦ (physicalResidualReplacementSample d A S p).2 i.castSucc) :=
    measurable_pi_lambda _ fun i ↦ (measurable_pi_apply i.castSucc).comp hSample.snd
  exact measurableSet_lt ((measurable_physicalClampedScheduleEnergy hB strength ε counterterm m hm
    (q ∘ Fin.castSucc) (q (Fin.last n)) x).comp (hSample.fst.prodMk hArray)) measurable_const

def physicalResidualClipped {n : ℕ} (B strength ε : ℝ)
    (d : C(UnitTorus, ℂ)) (A : Set UnitTorus) (S : Fin n → Set UnitTorus) :
    Set (PhysicalResidualScheduleInput n) :=
  let C := {ξ : C(UnitTorus, ℂ) | clampedPotential B strength ε ξ ≠ rawPotential strength ε ξ}
  ((Prod.fst ∘ physicalResidualOriginalSample d) ⁻¹' C) ∪
    ((Prod.fst ∘ physicalResidualReplacementSample d A S) ⁻¹' C)

theorem measurableSet_physicalResidualClipped {n : ℕ} {B : ℝ} (hB : 0 ≤ B) (strength ε : ℝ)
    (d : C(UnitTorus, ℂ)) (A : Set UnitTorus) (S : Fin n → Set UnitTorus)
    (hA : MeasurableSet A) (hS : ∀ i, MeasurableSet (S i)) :
    MeasurableSet (physicalResidualClipped B strength ε d A S) := by
  have hC := measurableSet_physicalPotentialClipped hB strength ε
  exact ((measurable_physicalResidualOriginalSample d).fst hC).union
    ((measurable_physicalResidualReplacementSample d A S hA hS).fst hC)

theorem physicalResidual_noClipping_of_not_mem {n : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (strength ε : ℝ) (d : C(UnitTorus, ℂ)) (A : Set UnitTorus) (S : Fin n → Set UnitTorus)
    (p : PhysicalResidualScheduleInput n) (hp : p ∉ physicalResidualClipped B strength ε d A S) :
    (∀ y, |coupling strength ε*((p.1.1.1+(p.1.2 : ℂ) • d : C(UnitTorus, ℂ)) y).re| ≤ B/ε^2) ∧
      (∀ y, |coupling strength ε*((p.1.1.2+(p.1.2 : ℂ) • d : C(UnitTorus, ℂ)) y).re| ≤ B/ε^2) := by
  have hOriginal : clampedPotential B strength ε (physicalResidualOriginalSample d p).1 =
      rawPotential strength ε (physicalResidualOriginalSample d p).1 :=
    not_ne_iff.mp (fun h ↦ hp (Or.inl h))
  have hReplacement : clampedPotential B strength ε (physicalResidualReplacementSample d A S p).1 =
      rawPotential strength ε (physicalResidualReplacementSample d A S p).1 :=
    not_ne_iff.mp (fun h ↦ hp (Or.inr h))
  exact ⟨(clampedPotential_eq_iff hB _).mp hOriginal,
    (clampedPotential_eq_iff hB _).mp hReplacement⟩

def physicalResidualGeometricScore {n : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (strength ε counterterm m : ℝ) (hm : 0 < m) (q : Fin n → ScreeningRadius)
    (r v c₀ c₁ : ℝ) (d : C(UnitTorus, ℂ)) (A : Set UnitTorus) (S : Fin n → Set UnitTorus)
    (E : Set UnitTorus) (p : PhysicalResidualScheduleInput n) : ℝ :=
  let U := clampedScreeningInitial hB strength ε counterterm id measurable_id
  let N := physicalScheduleRareCandidateCount m hm U q r E
  |p.1.2| / v+c₀+c₁*(N (physicalResidualOriginalSample d p)+N (physicalResidualReplacementSample d A S p))

theorem measurable_physicalResidualGeometricScore {n : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (strength ε counterterm m : ℝ) (hm : 0 < m) (q : Fin n → ScreeningRadius)
    (r v c₀ c₁ : ℝ) (d : C(UnitTorus, ℂ)) (A : Set UnitTorus) (S : Fin n → Set UnitTorus)
    (hA : MeasurableSet A) (hS : ∀ i, MeasurableSet (S i)) (E : Set UnitTorus) (hE : MeasurableSet E) :
    Measurable (physicalResidualGeometricScore hB strength ε counterterm m hm q r v c₀ c₁ d A S E) := by
  let U := clampedScreeningInitial hB strength ε counterterm
    (id : C(UnitTorus, ℂ) → C(UnitTorus, ℂ)) measurable_id
  have hC := measurable_physicalScheduleRareCandidateCount m hm U q r hE
  exact (measurable_fst.snd.abs.div_const v |>.add measurable_const).add
    (((hC.comp (measurable_physicalResidualOriginalSample d)).add
      (hC.comp (measurable_physicalResidualReplacementSample d A S hA hS))).const_mul c₁)

end
end FixedMass
