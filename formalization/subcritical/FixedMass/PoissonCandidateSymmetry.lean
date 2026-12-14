import FixedMass.ScreeningPhysicalPath

/-! Stationarity and coordinate-reflection invariance of the actual
marked Poisson law used by the physical screening path. -/

open Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped NNReal

noncomputable section
namespace FixedMass

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Change each candidate's location or mark without changing the
finite count or its order. -/
def mapCandidates (f : X → Y) (w : CandidateConfiguration X) : CandidateConfiguration Y :=
  candidateMk w.1 (fun i ↦ f (w.2 i))

theorem measurable_mapCandidates {f : X → Y} (hf : Measurable f) :
    Measurable (mapCandidates f) := by
  intro S hS
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro n
  exact ((measurable_candidate_mk n).comp
    (measurable_pi_lambda _ fun i ↦ hf.comp (measurable_pi_apply i))) hS

/-- A measure-preserving map of single marked centres preserves the
Poisson draw, including its count and every conditional location law. -/
theorem measurePreserving_mapCandidates {μ : Measure X} {ν : Measure Y}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : X → Y} (hf : MeasurePreserving f μ ν) (r : ℝ≥0) :
    MeasurePreserving (mapCandidates f) (poissonCandidates μ r) (poissonCandidates ν r) where
  measurable := measurable_mapCandidates hf.measurable
  map_eq := by
    rw [poissonCandidates, poissonCandidates, Measure.map_sum
      (measurable_mapCandidates hf.measurable).aemeasurable]
    congr 1
    funext n
    let M : (Fin n → X) → (Fin n → Y) := fun w i ↦ f (w i)
    have hM : MeasurePreserving M (Measure.pi (fun _ : Fin n ↦ μ))
        (Measure.pi (fun _ : Fin n ↦ ν)) :=
      measurePreserving_pi _ _ (fun _ ↦ hf)
    rw [Measure.map_smul, Measure.map_map (measurable_mapCandidates hf.measurable)
      (measurable_candidate_mk n)]
    change (poissonPMF r n) • ((Measure.pi (fun _ : Fin n ↦ μ)).map
      (candidateMk n ∘ M)) = _
    rw [← Measure.map_map (measurable_candidate_mk n) hM.measurable, hM.map_eq]

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- Reflect any chosen subset of the four circle coordinates. -/
def unitTorusCoordinateReflection (s : Fin 4 → Bool) (x : UnitTorus) : UnitTorus :=
  fun j ↦ if s j then -x j else x j

theorem measurePreserving_unitTorusCoordinateReflection (s : Fin 4 → Bool) :
    MeasurePreserving (unitTorusCoordinateReflection s) (volume : Measure UnitTorus) volume := by
  rw [volume_pi]
  unfold unitTorusCoordinateReflection
  apply measurePreserving_pi _ _ (f := fun (i : Fin 4) (y : AddCircle (1 : ℝ)) ↦
    if s i then -y else y)
  intro i
  by_cases h : s i
  · simpa [h] using Measure.measurePreserving_neg (volume : Measure (AddCircle (1 : ℝ)))
  · simpa [h] using (MeasurePreserving.id (volume : Measure (AddCircle (1 : ℝ))))

/-- A translation or reflection acts only on locations. The activation
marks and the candidate indices remain attached to their centres. -/
def mapMarkedCentres (f : UnitTorus → UnitTorus) : UnitTorusCandidate → UnitTorusCandidate :=
  mapCandidates (Prod.map f id)

theorem measurePreserving_mapMarkedCentres {f : UnitTorus → UnitTorus}
    (hf : MeasurePreserving f (volume : Measure UnitTorus) volume) (r : ℝ≥0) :
    MeasurePreserving (mapMarkedCentres f)
      (poissonCandidates unitTorusMarkedCentreLaw r)
      (poissonCandidates unitTorusMarkedCentreLaw r) := by
  apply measurePreserving_mapCandidates _ r
  refine ⟨hf.measurable.prodMap measurable_id, ?_⟩
  rw [unitTorusMarkedCentreLaw, ← Measure.map_prod_map _ _ hf.measurable measurable_id,
    hf.map_eq, Measure.map_id]

theorem measurePreserving_translateMarkedCentres (x : UnitTorus) (r : ℝ≥0) :
    MeasurePreserving (mapMarkedCentres (fun y ↦ x + y))
      (poissonCandidates unitTorusMarkedCentreLaw r)
      (poissonCandidates unitTorusMarkedCentreLaw r) :=
  measurePreserving_mapMarkedCentres (measurePreserving_add_left volume x) r

theorem measurePreserving_reflectMarkedCentres (s : Fin 4 → Bool) (r : ℝ≥0) :
    MeasurePreserving (mapMarkedCentres (unitTorusCoordinateReflection s))
      (poissonCandidates unitTorusMarkedCentreLaw r)
      (poissonCandidates unitTorusMarkedCentreLaw r) :=
  measurePreserving_mapMarkedCentres (measurePreserving_unitTorusCoordinateReflection s) r

section Path

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The induced symmetry of the complete screening sample, at all
radii together. The underlying noise transformation is supplied
separately so one can combine it with the original-noise law. -/
def mapScreeningSamples {n : ℕ} (a : Ω → Ω) (f : UnitTorus → UnitTorus) :
    (Ω × (Fin n → UnitTorusCandidate)) → (Ω × (Fin n → UnitTorusCandidate)) :=
  Prod.map a (fun w i ↦ mapMarkedCentres f (w i))

theorem measurePreserving_mapScreeningSamples {n : ℕ} [IsProbabilityMeasure P]
    (L : ℝ) (q : Fin n → ScreeningRadius) {a : Ω → Ω} {f : UnitTorus → UnitTorus}
    (ha : MeasurePreserving a P P)
    (hf : MeasurePreserving f (volume : Measure UnitTorus) volume) :
    MeasurePreserving (mapScreeningSamples a f)
      (physicalScreeningProductLaw P L q) (physicalScreeningProductLaw P L q) := by
  let ν : Fin n → Measure UnitTorusCandidate :=
    fun i ↦ poissonCandidates unitTorusMarkedCentreLaw ((q i).poissonRate L)
  letI : ∀ i : Fin n, IsProbabilityMeasure (ν i) := fun i ↦
    poissonCandidates_isProbabilityMeasure unitTorusMarkedCentreLaw ((q i).poissonRate L)
  have hCentre : MeasurePreserving (fun w i ↦ mapMarkedCentres f (w i))
      (Measure.pi ν) (Measure.pi ν) :=
    measurePreserving_pi ν ν (fun i ↦ measurePreserving_mapMarkedCentres hf ((q i).poissonRate L))
  refine ⟨ha.measurable.prodMap hCentre.measurable, ?_⟩
  change (P.prod (Measure.pi ν)).map (Prod.map a _) = _
  rw [← Measure.map_prod_map _ _ ha.measurable hCentre.measurable, ha.map_eq, hCentre.map_eq]
  rfl

end Path
end FixedMass
