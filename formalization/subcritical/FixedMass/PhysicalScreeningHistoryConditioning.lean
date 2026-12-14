import FixedMass.PhysicalScreeningGaussianLaw
import FixedMass.PhysicalScreeningHistoryLaw
import FixedMass.PhysicalScreeningHistoryGaussian
import FixedMass.ScreeningPathLaw
import FixedMass.ScreeningPhysicalFreshMarks
import FixedMass.PoissonScheduleConditioning

/-! Identify the conditioned history path with the original physical operator. -/

open Function MeasureTheory PAM4D

namespace FixedMass
noncomputable section

local instance physicalScreeningHistoryConditioning_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def reconstructedGaussianNoise (p : C(UnitTorus, ℂ) × ℝ) : C(UnitTorus, ℂ) :=
  p.1 + ContinuousMap.const UnitTorus (p.2 : ℂ)

theorem continuous_reconstructedGaussianNoise : Continuous reconstructedGaussianNoise :=
  continuous_fst.add (continuous_unitTorusConstantNoise.comp continuous_snd)

theorem clampedScreeningInitial_reindex {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {B : ℝ} (hB : 0 ≤ B) (strength ε counterterm : ℝ) (ξ : Ω → C(UnitTorus, ℂ))
    (hξ : Measurable ξ) (f : Ξ → Ω) (hf : Measurable f) :
    (clampedScreeningInitial hB strength ε counterterm ξ hξ).reindex f hf =
      clampedScreeningInitial hB strength ε counterterm (ξ ∘ f) (hξ.comp hf) := by
  apply ScreeningPotentialSection.ext_value_bound <;> rfl

theorem constantGaussianScreeningInitial_eq_reindex_noise {B : ℝ} (hB : 0 ≤ B)
    (strength ε counterterm : ℝ) (noise : C(UnitTorus, ℂ)) :
    constantGaussianScreeningInitial hB strength ε counterterm noise =
      (clampedScreeningInitial hB strength ε counterterm reconstructedGaussianNoise
        continuous_reconstructedGaussianNoise.measurable).reindex (fun t ↦ (noise, t))
          (measurable_const.prodMk measurable_id) := by
  rw [clampedScreeningInitial_reindex]
  unfold constantGaussianScreeningInitial
  congr 1
  ext t x
  simp [reconstructedGaussianNoise]

theorem physicalScreeningOnProduct_operator_fixedConfig {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} (m : ℝ) (hm : 0 < m) (U : ScreeningPotentialSection Ω) (q : Fin n → ScreeningRadius)
    (c : Fin n → UnitTorusCandidate) (ω : Ω) :
    (physicalScreeningOnProduct m hm U q).operator (ω,c) =
      (physicalScreeningPath m hm U (List.ofFn fun i : Fin n ↦
        ⟨q i, fun _ ↦ c i, measurable_const⟩)).operator ω := by
  let ψ : Ω → Ω × (Fin n → UnitTorusCandidate) := fun ω' ↦ (ω',c)
  have hψ : Measurable ψ := measurable_id.prodMk measurable_const
  rw [← ScreeningPotentialSection.operator_reindex (physicalScreeningOnProduct m hm U q) ψ hψ ω,
    physicalScreeningOnProduct_eq_path]
  change ((physicalScreeningPath m hm (U.reindex Prod.fst measurable_fst) (screeningProductSteps q)).reindex ψ hψ).operator ω = _
  rw [← physicalScreeningPath_reindex, screeningProductSteps, List.map_ofFn]
  have hU : (U.reindex Prod.fst measurable_fst).reindex ψ hψ = U := by
    apply ScreeningPotentialSection.ext_value_bound <;> rfl
  rw [hU]
  rfl

theorem physicalScreeningOnProduct_operator_locationMarks {Ω : Type*} [MeasurableSpace Ω]
    (m : ℝ) (hm : 0 < m) (U : ScreeningPotentialSection Ω) (ss : List ScreeningLocationStage)
    (u : ScreeningLocationMarks ss) (ω : Ω) :
    let q (i : Fin ss.length) := (ss.get i).radius
    let c (i : Fin ss.length) := (ss.get i).marked (screeningLocationMarksAt ss u i)
    (physicalScreeningOnProduct m hm U q).operator (ω,c) =
      (physicalScreeningPath m hm U (screeningLocationMarkedSteps ss u)).operator ω := by
  intro q c
  rw [physicalScreeningOnProduct_operator_fixedConfig, screeningLocationMarkedSteps_eq_ofFn]

theorem physicalScreeningOnProduct_operator_locationGaussianMarks
    (m : ℝ) (hm : 0 < m) {B : ℝ} (hB : 0 ≤ B) (strength ε counterterm : ℝ)
    (ss : List ScreeningLocationStage) (u : ScreeningLocationMarks ss) (noise : C(UnitTorus, ℂ)) (t : ℝ) :
    let U := clampedScreeningInitial hB strength ε counterterm reconstructedGaussianNoise continuous_reconstructedGaussianNoise.measurable
    let q (i : Fin ss.length) := (ss.get i).radius
    let c (i : Fin ss.length) := (ss.get i).marked (screeningLocationMarksAt ss u i)
    (physicalScreeningOnProduct m hm U q).operator ((noise,t),c) =
      (physicalScreeningPath m hm (constantGaussianScreeningInitial hB strength ε counterterm noise)
        (screeningLocationMarkedSteps ss u)).operator t := by
  intro U q c
  rw [physicalScreeningOnProduct_operator_locationMarks, constantGaussianScreeningInitial_eq_reindex_noise]
  let η : ℝ → C(UnitTorus, ℂ) × ℝ := fun s ↦ (noise,s)
  have hη : Measurable η := measurable_const.prodMk measurable_id
  rw [← ScreeningPotentialSection.operator_reindex
    (physicalScreeningPath m hm U (screeningLocationMarkedSteps ss u)) η hη t,
    ← physicalScreeningPath_reindex]
  rw [screeningLocationMarkedSteps_eq_ofFn, List.map_ofFn, screeningLocationMarkedSteps_eq_ofFn]
  rfl

def screeningLocationStagesAtCounts {n : ℕ} (q : Fin n → ScreeningRadius) (k : Fin n → ℕ)
    (c : ∀ i, Fin (k i) → UnitTorus) : List ScreeningLocationStage :=
  List.ofFn fun i : Fin n ↦ ⟨q i, k i, c i⟩

@[simp] theorem screeningLocationStagesAtCounts_length {n : ℕ} (q : Fin n → ScreeningRadius) (k : Fin n → ℕ)
    (c : ∀ i, Fin (k i) → UnitTorus) : (screeningLocationStagesAtCounts q k c).length = n :=
  List.length_ofFn

theorem screeningLocationStagesAtCounts_get {n : ℕ} (q : Fin n → ScreeningRadius) (k : Fin n → ℕ)
    (c : ∀ i, Fin (k i) → UnitTorus) (i : Fin n) :
    (screeningLocationStagesAtCounts q k c).get (Fin.cast (screeningLocationStagesAtCounts_length q k c).symm i) =
      ⟨q i, k i, c i⟩ := by
  simp [screeningLocationStagesAtCounts, List.get_ofFn]

def screeningLocationMarksAtCounts {n : ℕ} (q : Fin n → ScreeningRadius) (k : Fin n → ℕ)
    (c : ∀ i, Fin (k i) → UnitTorus) (u : ScreeningLocationMarks (screeningLocationStagesAtCounts q k c))
    (i : Fin n) (j : Fin (k i)) : ℝ :=
  let l := screeningLocationStagesAtCounts_length q k c
  let i' := Fin.cast l.symm i
  let hj : k i = ((screeningLocationStagesAtCounts q k c).get i').count :=
    (congrArg ScreeningLocationStage.count (screeningLocationStagesAtCounts_get q k c i)).symm
  screeningLocationMarksAt (screeningLocationStagesAtCounts q k c) u i' (Fin.cast hj j)

theorem measurePreserving_screeningLocationMarksAtCounts {n : ℕ} (q : Fin n → ScreeningRadius) (k : Fin n → ℕ)
    (c : ∀ i, Fin (k i) → UnitTorus) :
    MeasurePreserving (screeningLocationMarksAtCounts q k c)
      (screeningLocationMarksMeasure (screeningLocationStagesAtCounts q k c))
      (Measure.pi fun i : Fin n ↦ Measure.pi fun _ : Fin (k i) ↦ ActivationDecisionTree.uniformMark) := by
  let s := screeningLocationStagesAtCounts q k c
  let e := finCongr (screeningLocationStagesAtCounts_length q k c).symm
  let μ (i : Fin s.length) := Measure.pi fun _ : Fin (s.get i).count ↦ ActivationDecisionTree.uniformMark
  let b (i : Fin n) : Fin (s.get (e i)).count ≃ Fin (k i) :=
    finCongr (congrArg ScreeningLocationStage.count (screeningLocationStagesAtCounts_get q k c i))
  have hI := (measurePreserving_piCongrLeft μ e).symm _
  have hJ (i : Fin n) : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin (k i) ↦ ℝ) (b i))
      (μ (e i)) (Measure.pi fun _ : Fin (k i) ↦ ActivationDecisionTree.uniformMark) :=
    measurePreserving_piCongrLeft (fun _ : Fin (k i) ↦ ActivationDecisionTree.uniformMark) (b i)
  have hFin := (measurePreserving_pi (fun i ↦ μ (e i)) _ hJ).comp
    (hI.comp (measurePreserving_screeningLocationMarksAt s))
  exact hFin

private theorem screeningLocationMarked_transport (s s' : ScreeningLocationStage) (h : s = s')
    (u : Fin s.count → ℝ) :
    s'.marked (fun i ↦ u (Fin.cast (congrArg ScreeningLocationStage.count h).symm i)) = s.marked u := by
  subst s'
  rfl

theorem screeningLocationMarkedSteps_eq_ofCounted {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (q : Fin n → ScreeningRadius) (k : Fin n → ℕ) (c : ∀ i, Fin (k i) → UnitTorus)
    (u : ScreeningLocationMarks (screeningLocationStagesAtCounts q k c)) :
    let ss := screeningLocationStagesAtCounts q k c
    List.ofFn (fun i : Fin n ↦ (⟨q i, fun _ ↦ unitTorusPoissonScheduleAtCounts k c
      (screeningLocationMarksAtCounts q k c u) i, measurable_const⟩ : ScreeningStep Ω)) =
        screeningLocationMarkedSteps ss u := by
  intro ss
  rw [screeningLocationMarkedSteps_eq_ofFn]
  apply List.ext_getElem (by simp [ss])
  intro i hi hj
  simp only [List.getElem_ofFn]
  have hi' : i < n := by simpa only [List.length_ofFn] using hi
  let x : Fin n := ⟨i,hi'⟩
  have he := screeningLocationStagesAtCounts_get q k c x
  let j : Fin ss.length := Fin.cast (screeningLocationStagesAtCounts_length q k c).symm x
  have hr : (ss.get j).radius = q x := congrArg ScreeningLocationStage.radius he
  change (⟨q x, fun _ ↦ unitTorusPoissonScheduleAtCounts k c (screeningLocationMarksAtCounts q k c u) x,
    measurable_const⟩ : ScreeningStep Ω) = ⟨(ss.get j).radius, fun _ ↦ (ss.get j).marked
      (screeningLocationMarksAt ss u j), measurable_const⟩
  have hC : unitTorusPoissonScheduleAtCounts k c (screeningLocationMarksAtCounts q k c u) x =
      (ss.get j).marked (screeningLocationMarksAt ss u j) := by
    exact screeningLocationMarked_transport _ _ he (screeningLocationMarksAt ss u j)
  rw [hr, hC]

theorem physicalScreeningOnProduct_operator_countedGaussianMarks
    {n : ℕ} (m : ℝ) (hm : 0 < m) {B : ℝ} (hB : 0 ≤ B) (strength ε counterterm : ℝ)
    (q : Fin n → ScreeningRadius) (k : Fin n → ℕ) (c : ∀ i, Fin (k i) → UnitTorus)
    (u : ScreeningLocationMarks (screeningLocationStagesAtCounts q k c)) (noise : C(UnitTorus, ℂ)) (t : ℝ) :
    let U := clampedScreeningInitial hB strength ε counterterm reconstructedGaussianNoise continuous_reconstructedGaussianNoise.measurable
    let ss := screeningLocationStagesAtCounts q k c
    (physicalScreeningOnProduct m hm U q).operator ((noise,t),unitTorusPoissonScheduleAtCounts k c
      (screeningLocationMarksAtCounts q k c u)) =
      (physicalScreeningPath m hm (constantGaussianScreeningInitial hB strength ε counterterm noise)
        (screeningLocationMarkedSteps ss u)).operator t := by
  intro U ss
  let η : ℝ → C(UnitTorus, ℂ) × ℝ := fun s ↦ (noise,s)
  have hη : Measurable η := measurable_const.prodMk measurable_id
  rw [physicalScreeningOnProduct_operator_fixedConfig, constantGaussianScreeningInitial_eq_reindex_noise,
    ← ScreeningPotentialSection.operator_reindex _ η hη t, ← physicalScreeningPath_reindex, List.map_ofFn]
  change ((physicalScreeningPath m hm (U.reindex η hη) (List.ofFn fun i : Fin n ↦
    ⟨q i, fun _ ↦ unitTorusPoissonScheduleAtCounts k c (screeningLocationMarksAtCounts q k c u) i,
      measurable_const⟩)).operator t) = _
  rw [screeningLocationMarkedSteps_eq_ofCounted]


end
end FixedMass
