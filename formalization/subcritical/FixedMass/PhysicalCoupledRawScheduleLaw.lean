import FixedMass.PhysicalCoupledRawPoissonMarks
import FixedMass.PoissonScheduleConditioning

/-! Measurable assembly of the original and replaced marked schedules
from the two actual independent Poisson inputs. -/

open Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace FixedMass
noncomputable section

theorem measurable_physicalRawPoissonResampling
    (A S : Set UnitTorus) (hA : MeasurableSet A) (hS : MeasurableSet S) :
    Measurable (physicalRawPoissonResampling A S) := by
  have hB : MeasurableSet ((Prod.fst : UnitTorus × ℝ → UnitTorus) ⁻¹' A) := measurable_fst hA
  have hSel := (measurePreserving_poisson_doubleMark_selected S hS 0).measurable
  exact (measurable_appendCandidates (0,0)).comp
    (((measurable_restrictCandidates hB).comp measurable_snd).prodMk
      ((measurable_restrictCandidates hB.compl).comp (hSel.comp measurable_fst)))

def physicalRawOriginalSchedule {n : ℕ}
    (w : Fin n → CandidateConfiguration (UnitTorus × (ℝ × ℝ))) :
    Fin n → UnitTorusCandidate := fun i ↦ mapCandidates primaryUnitTorusMark (w i)

def physicalRawReplacementSchedule {n : ℕ} (A : Set UnitTorus) (S : Fin n → Set UnitTorus)
    (w : (Fin n → CandidateConfiguration (UnitTorus × (ℝ × ℝ))) × (Fin n → UnitTorusCandidate)) :
    Fin n → UnitTorusCandidate := fun i ↦ physicalRawPoissonResampling A (S i) (w.1 i,w.2 i)

theorem measurePreserving_physicalRawOriginalSchedule {n : ℕ} (r : Fin n → ℝ≥0) :
    MeasurePreserving (physicalRawOriginalSchedule (n := n))
      (Measure.pi fun i ↦ poissonCandidates unitTorusDoubleMarkedCentreLaw (r i))
      (Measure.pi fun i ↦ poissonCandidates unitTorusMarkedCentreLaw (r i)) :=
  measurePreserving_pi _ _ (fun i ↦ measurePreserving_poisson_doubleMark_primary (r i))

theorem measurable_physicalRawReplacementSchedule {n : ℕ} (A : Set UnitTorus)
    (S : Fin n → Set UnitTorus) (hA : MeasurableSet A) (hS : ∀ i, MeasurableSet (S i)) :
    Measurable (physicalRawReplacementSchedule A S) :=
  measurable_pi_lambda _ fun i ↦ (measurable_physicalRawPoissonResampling A (S i) hA (hS i)).comp
    (((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd))

/-- The replaced schedule has exactly the law of the independent original
stages grouped into their two regional lists. -/
theorem map_physicalRawReplacementSchedule_grouped {n : ℕ} (r : Fin n → ℝ≥0)
    (A : Set UnitTorus) (S : Fin n → Set UnitTorus) (hA : MeasurableSet A)
    (hS : ∀ i, MeasurableSet (S i)) :
    ((Measure.pi fun i ↦ poissonCandidates unitTorusDoubleMarkedCentreLaw (r i)).prod
      (Measure.pi fun i ↦ poissonCandidates unitTorusMarkedCentreLaw (r i))).map
      (physicalRawReplacementSchedule A S) =
    (Measure.pi fun i ↦ poissonCandidates unitTorusMarkedCentreLaw (r i)).map
      (fun w i ↦ appendCandidates
        (restrictCandidates (Prod.fst ⁻¹' A) (w i),restrictCandidates (Prod.fst ⁻¹' A)ᶜ (w i))) := by
  let W := CandidateConfiguration (UnitTorus × (ℝ × ℝ))
  let Z := UnitTorusCandidate
  let P (i : Fin n) : Measure W := poissonCandidates unitTorusDoubleMarkedCentreLaw (r i)
  let Q (i : Fin n) : Measure Z := poissonCandidates unitTorusMarkedCentreLaw (r i)
  let g (i : Fin n) := physicalRawPoissonResampling A (S i)
  let D : Set (UnitTorus × ℝ) := Prod.fst ⁻¹' A
  let group (w : Z) := appendCandidates (restrictCandidates D w,restrictCandidates Dᶜ w)
  let e := MeasurableEquiv.arrowProdEquivProdArrow W Z (Fin n)
  have hD : MeasurableSet D := measurable_fst hA
  have hGroup : Measurable group := (measurable_appendCandidates (0,0)).comp
    ((measurable_restrictCandidates hD).prodMk (measurable_restrictCandidates hD.compl))
  have hg (i : Fin n) : MeasurePreserving (g i) ((P i).prod (Q i)) ((Q i).map group) :=
    ⟨measurable_physicalRawPoissonResampling A (S i) hA (hS i),by
      simpa only [g,P,Q,group,D,id] using
        map_physicalRawPoissonResampling_grouped A (S i) hA (hS i) (r i) id measurable_id⟩
  have hEq := (measurePreserving_pi _ _ hg).comp
    ((measurePreserving_arrowProdEquivProdArrow W Z (Fin n) P Q).symm e)
  have hGroupLaw := measurePreserving_pi Q (fun i ↦ (Q i).map group)
    (fun _ ↦ ⟨hGroup,rfl⟩)
  exact hEq.map_eq.trans hGroupLaw.map_eq.symm

theorem map_physicalRawReplacementSchedule_of_sameEntries
    {Y : Type*} [MeasurableSpace Y] {n : ℕ} (r : Fin n → ℝ≥0)
    (A : Set UnitTorus) (S : Fin n → Set UnitTorus) (hA : MeasurableSet A)
    (hS : ∀ i, MeasurableSet (S i)) (F : (Fin n → UnitTorusCandidate) → Y)
    (hF : Measurable F) (hInv : ∀ u v, (∀ i, (u i).sameEntries (v i)) → F u = F v) :
    ((Measure.pi fun i ↦ poissonCandidates unitTorusDoubleMarkedCentreLaw (r i)).prod
      (Measure.pi fun i ↦ poissonCandidates unitTorusMarkedCentreLaw (r i))).map
      (F ∘ physicalRawReplacementSchedule A S) =
    (Measure.pi fun i ↦ poissonCandidates unitTorusMarkedCentreLaw (r i)).map F := by
  let D : Set (UnitTorus × ℝ) := Prod.fst ⁻¹' A
  let group (w : Fin n → UnitTorusCandidate) (i : Fin n) :=
    appendCandidates (restrictCandidates D (w i),restrictCandidates Dᶜ (w i))
  have hD : MeasurableSet D := measurable_fst hA
  have hG : Measurable group := measurable_pi_lambda _ fun i ↦
    ((measurable_appendCandidates (0,0)).comp
      ((measurable_restrictCandidates hD).prodMk (measurable_restrictCandidates hD.compl))).comp
        (measurable_pi_apply i)
  have hSame : F ∘ group = F := funext fun w ↦ hInv (group w) w
    (fun i H ↦ exists_groupedCandidates_iff D (w i) H)
  rw [← Measure.map_map hF (measurable_physicalRawReplacementSchedule A S hA hS),
    map_physicalRawReplacementSchedule_grouped r A S hA hS,Measure.map_map hF hG,hSame]

/-- Add an independent field to the resampled schedule. The field can
itself be a measurable statistic of a pair of white-noise samples. -/
theorem map_physicalRawReplacementSchedule_independent_data_of_grouping
    {X Ψ Y : Type*} [MeasurableSpace X] [MeasurableSpace Ψ] [MeasurableSpace Y]
    (P : Measure Ψ) [IsFiniteMeasure P] (a : Ψ → X) (ha : Measurable a) {n : ℕ} (r : Fin n → ℝ≥0)
    (A : Set UnitTorus) (S : Fin n → Set UnitTorus) (hA : MeasurableSet A)
    (hS : ∀ i, MeasurableSet (S i)) (F : X × (Fin n → UnitTorusCandidate) → Y)
    (hF : Measurable F) (hInv : ∀ x w, F (x,fun i ↦ appendCandidates
      (restrictCandidates (Prod.fst ⁻¹' A) (w i),restrictCandidates (Prod.fst ⁻¹' A)ᶜ (w i))) = F (x,w)) :
    (P.prod ((Measure.pi fun i ↦ poissonCandidates unitTorusDoubleMarkedCentreLaw (r i)).prod
      (Measure.pi fun i ↦ poissonCandidates unitTorusMarkedCentreLaw (r i)))).map
      (F ∘ Prod.map a (physicalRawReplacementSchedule A S)) =
    ((P.map a).prod (Measure.pi fun i ↦ poissonCandidates unitTorusMarkedCentreLaw (r i))).map F := by
  let D : Set (UnitTorus × ℝ) := Prod.fst ⁻¹' A
  let group (w : Fin n → UnitTorusCandidate) (i : Fin n) :=
    appendCandidates (restrictCandidates D (w i),restrictCandidates Dᶜ (w i))
  have hD : MeasurableSet D := measurable_fst hA
  have hG : Measurable group := measurable_pi_lambda _ fun i ↦
    ((measurable_appendCandidates (0,0)).comp
      ((measurable_restrictCandidates hD).prodMk (measurable_restrictCandidates hD.compl))).comp
        (measurable_pi_apply i)
  have hSame : F ∘ Prod.map id group = F := funext fun p ↦ hInv p.1 p.2
  have hM := measurable_physicalRawReplacementSchedule A S hA hS
  let M₀ (i : Fin n) := poissonCandidates unitTorusDoubleMarkedCentreLaw (r i)
  let M₁ (i : Fin n) := poissonCandidates unitTorusMarkedCentreLaw (r i)
  letI : ∀ i, IsProbabilityMeasure (M₀ i) := fun _ ↦ poissonCandidates_isProbabilityMeasure _ _
  letI : ∀ i, IsProbabilityMeasure (M₁ i) := fun _ ↦ poissonCandidates_isProbabilityMeasure _ _
  letI : IsProbabilityMeasure (Measure.pi M₀) := Measure.pi.instIsProbabilityMeasure _
  letI : IsProbabilityMeasure (Measure.pi M₁) := Measure.pi.instIsProbabilityMeasure _
  change (P.prod ((Measure.pi M₀).prod (Measure.pi M₁))).map
    (F ∘ Prod.map a (physicalRawReplacementSchedule A S)) =
    ((P.map a).prod (Measure.pi M₁)).map F
  have hReorder : (((P.map a).prod (Measure.pi M₁)).map (Prod.map id group)) =
      (P.map a).prod ((Measure.pi M₁).map group) := by
    rw [← Measure.map_prod_map _ _ measurable_id hG,Measure.map_id]
  rw [← Measure.map_map hF (ha.prodMap hM),← Measure.map_prod_map _ _ ha hM,
    map_physicalRawReplacementSchedule_grouped r A S hA hS]
  change ((P.map a).prod ((Measure.pi M₁).map group)).map F = _
  rw [← hReorder,Measure.map_map hF (measurable_id.prodMap hG),hSame]

theorem map_physicalRawReplacementSchedule_independent_data_of_sameEntries
    {X Ψ Y : Type*} [MeasurableSpace X] [MeasurableSpace Ψ] [MeasurableSpace Y]
    (P : Measure Ψ) [IsFiniteMeasure P] (a : Ψ → X) (ha : Measurable a) {n : ℕ} (r : Fin n → ℝ≥0)
    (A : Set UnitTorus) (S : Fin n → Set UnitTorus) (hA : MeasurableSet A)
    (hS : ∀ i, MeasurableSet (S i)) (F : X × (Fin n → UnitTorusCandidate) → Y)
    (hF : Measurable F) (hInv : ∀ x u v, (∀ i, (u i).sameEntries (v i)) → F (x,u) = F (x,v)) :
    (P.prod ((Measure.pi fun i ↦ poissonCandidates unitTorusDoubleMarkedCentreLaw (r i)).prod
      (Measure.pi fun i ↦ poissonCandidates unitTorusMarkedCentreLaw (r i)))).map
      (F ∘ Prod.map a (physicalRawReplacementSchedule A S)) =
    ((P.map a).prod (Measure.pi fun i ↦ poissonCandidates unitTorusMarkedCentreLaw (r i))).map F :=
  map_physicalRawReplacementSchedule_independent_data_of_grouping P a ha r A S hA hS F hF
    (fun x w ↦ hInv x _ _ (fun i H ↦ exists_groupedCandidates_iff (Prod.fst ⁻¹' A) (w i) H))

end
end FixedMass
