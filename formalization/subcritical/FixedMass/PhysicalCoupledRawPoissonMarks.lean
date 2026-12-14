import FixedMass.PhysicalCoupledCentreCounts

/-! An actual marked Poisson experiment with a spare fresh mark at
every original centre. The selected mark is renewed on the shell and
shared on the exterior. -/

open Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal FixedMass InnerProductSpace NNReal

noncomputable section
namespace FixedMass

local instance physicalCoupledRawPoissonMarks_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

local instance physicalCoupledRawPoissonMarks_unitVolume : IsProbabilityMeasure (volume : Measure UnitTorus) where
  measure_univ := by rw [torusVolume4]; norm_num

def unitTorusDoubleMarkedCentreLaw : Measure (UnitTorus × (ℝ × ℝ)) :=
  (volume : Measure UnitTorus).prod
    (ActivationDecisionTree.uniformMark.prod ActivationDecisionTree.uniformMark)

instance : IsProbabilityMeasure unitTorusDoubleMarkedCentreLaw := by
  unfold unitTorusDoubleMarkedCentreLaw
  infer_instance

def primaryUnitTorusMark (p : UnitTorus × (ℝ × ℝ)) : UnitTorus × ℝ := (p.1,p.2.1)

def selectedUnitTorusMark (S : Set UnitTorus) (p : UnitTorus × (ℝ × ℝ)) : UnitTorus × ℝ := by
  classical
  exact (p.1,if p.1 ∈ S then p.2.2 else p.2.1)

theorem measurePreserving_primaryUnitTorusMark :
    MeasurePreserving primaryUnitTorusMark unitTorusDoubleMarkedCentreLaw unitTorusMarkedCentreLaw := by
  refine ⟨measurable_fst.prodMk measurable_snd.fst,?_⟩
  change (volume.prod (ActivationDecisionTree.uniformMark.prod ActivationDecisionTree.uniformMark)).map
    (Prod.map id Prod.fst) = volume.prod ActivationDecisionTree.uniformMark
  rw [← Measure.map_prod_map _ _ measurable_id measurable_fst,Measure.map_id,Measure.map_fst_prod]
  simp

theorem measurePreserving_selectedUnitTorusMark (S : Set UnitTorus) (hS : MeasurableSet S) :
    MeasurePreserving (selectedUnitTorusMark S) unitTorusDoubleMarkedCentreLaw unitTorusMarkedCentreLaw := by
  classical
  let ν := ActivationDecisionTree.uniformMark
  have hM : Measurable (selectedUnitTorusMark S) :=
    measurable_fst.prodMk
      (Measurable.ite (measurable_fst hS) measurable_snd.snd measurable_snd.fst)
  refine ⟨hM,?_⟩
  change unitTorusDoubleMarkedCentreLaw.map (selectedUnitTorusMark S) = (volume : Measure UnitTorus).prod ν
  symm
  apply Measure.prod_eq
  intro A T hA hT
  let B₁ := (A∩S) ×ˢ ((univ : Set ℝ) ×ˢ T)
  let B₀ := (A∩Sᶜ) ×ˢ (T ×ˢ (univ : Set ℝ))
  have hB : (selectedUnitTorusMark S) ⁻¹' (A ×ˢ T) = B₁∪B₀ := by
    ext p
    by_cases h : p.1 ∈ S <;> simp [selectedUnitTorusMark,B₁,B₀,h]
  have hDis : Disjoint B₁ B₀ := by
    refine disjoint_left.mpr fun p hp hq ↦ ?_
    exact hq.1.2 hp.1.2
  have hB₀ : MeasurableSet B₀ := (hA.inter hS.compl).prod (hT.prod MeasurableSet.univ)
  rw [Measure.map_apply hM (hA.prod hT),hB,measure_union hDis hB₀]
  change (volume.prod (ν.prod ν)) B₁ + (volume.prod (ν.prod ν)) B₀ =
    (volume : Measure UnitTorus) A*ν T
  simp only [B₁,B₀,Measure.prod_prod,measure_univ,one_mul,mul_one,← add_mul]
  have hAUnion : A∩S ∪ A∩Sᶜ = A := by ext x; by_cases h : x ∈ S <;> simp [h]
  have hADis : Disjoint (A∩S) (A∩Sᶜ) :=
    disjoint_left.mpr fun p hp hq ↦ hq.2 hp.2
  rw [← measure_union hADis (hA.inter hS.compl),hAUnion]

/-- The two mark selections both retain the literal marked Poisson
marginal before resampling the independent replacement region. -/
theorem measurePreserving_poisson_doubleMark_primary (rate : ℝ≥0) :
    MeasurePreserving (mapCandidates primaryUnitTorusMark)
      (poissonCandidates unitTorusDoubleMarkedCentreLaw rate)
      (poissonCandidates unitTorusMarkedCentreLaw rate) :=
  measurePreserving_mapCandidates measurePreserving_primaryUnitTorusMark rate

theorem measurePreserving_poisson_doubleMark_selected (S : Set UnitTorus) (hS : MeasurableSet S) (rate : ℝ≥0) :
    MeasurePreserving (mapCandidates (selectedUnitTorusMark S))
      (poissonCandidates unitTorusDoubleMarkedCentreLaw rate)
      (poissonCandidates unitTorusMarkedCentreLaw rate) :=
  measurePreserving_mapCandidates (measurePreserving_selectedUnitTorusMark S hS) rate

def physicalRawPoissonResampling (A S : Set UnitTorus)
    (p : CandidateConfiguration (UnitTorus × (ℝ × ℝ)) × UnitTorusCandidate) : UnitTorusCandidate :=
  appendCandidates (restrictCandidates (Prod.fst ⁻¹' A) p.2,
    restrictCandidates (Prod.fst ⁻¹' A)ᶜ (mapCandidates (selectedUnitTorusMark S) p.1))

theorem map_physicalRawPoissonResampling_grouped
    {Y : Type*} [MeasurableSpace Y] (A S : Set UnitTorus) (hA : MeasurableSet A) (hS : MeasurableSet S)
    (rate : ℝ≥0) (F : UnitTorusCandidate → Y) (hF : Measurable F) :
    ((poissonCandidates unitTorusDoubleMarkedCentreLaw rate).prod
      (poissonCandidates unitTorusMarkedCentreLaw rate)).map (fun p ↦ F (physicalRawPoissonResampling A S p)) =
      (poissonCandidates unitTorusMarkedCentreLaw rate).map (fun w ↦ F (appendCandidates
        (restrictCandidates (Prod.fst ⁻¹' A) w,restrictCandidates (Prod.fst ⁻¹' A)ᶜ w))) := by
  let ν := poissonCandidates unitTorusMarkedCentreLaw rate
  let ρ := poissonCandidates unitTorusDoubleMarkedCentreLaw rate
  let G (p : CandidateConfiguration (UnitTorus × (ℝ × ℝ)) × UnitTorusCandidate) :=
    (p.2,mapCandidates (selectedUnitTorusMark S) p.1)
  let B : Set (UnitTorus × ℝ) := Prod.fst ⁻¹' A
  let H (p : UnitTorusCandidate × UnitTorusCandidate) :=
    F (appendCandidates (restrictCandidates B p.1,restrictCandidates Bᶜ p.2))
  have hB : MeasurableSet B := measurable_fst hA
  have hSel := measurePreserving_poisson_doubleMark_selected S hS rate
  have hG : Measurable G := measurable_snd.prodMk (hSel.measurable.comp measurable_fst)
  have hGM : (ρ.prod ν).map G = ν.prod ν := by
    change (ρ.prod ν).map (Prod.swap ∘ Prod.map (mapCandidates (selectedUnitTorusMark S)) id) = _
    rw [← Measure.map_map measurable_swap (hSel.measurable.prodMap measurable_id),
      ← Measure.map_prod_map _ _ hSel.measurable measurable_id,hSel.map_eq,Measure.map_id,
      Measure.measurePreserving_swap.map_eq]
  have hH : Measurable H := hF.comp ((measurable_appendCandidates (0,0)).comp
    ((measurable_restrictCandidates hB).prodMap (measurable_restrictCandidates hB.compl)))
  change (ρ.prod ν).map (H ∘ G) = _
  rw [← Measure.map_map hH hG,hGM]
  exact law_resample_poisson_outside_grouped (0,0) unitTorusMarkedCentreLaw rate B hB F hF

theorem map_physicalRawPoissonResampling
    {Y : Type*} [MeasurableSpace Y] (A S : Set UnitTorus) (hA : MeasurableSet A) (hS : MeasurableSet S)
    (rate : ℝ≥0) (F : UnitTorusCandidate → Y) (hF : Measurable F)
    (hGrouped : ∀ w : UnitTorusCandidate, F (appendCandidates
      (restrictCandidates (Prod.fst ⁻¹' A) w,restrictCandidates (Prod.fst ⁻¹' A)ᶜ w)) = F w) :
    ((poissonCandidates unitTorusDoubleMarkedCentreLaw rate).prod
      (poissonCandidates unitTorusMarkedCentreLaw rate)).map (fun p ↦ F (physicalRawPoissonResampling A S p)) =
      (poissonCandidates unitTorusMarkedCentreLaw rate).map F := by
  rw [map_physicalRawPoissonResampling_grouped A S hA hS rate F hF,funext hGrouped]

theorem physicalRawPoissonResampling_inside_sameEntries (A S : Set UnitTorus)
    (p : CandidateConfiguration (UnitTorus × (ℝ × ℝ)) × UnitTorusCandidate) :
    (restrictCandidates (Prod.fst ⁻¹' A) (physicalRawPoissonResampling A S p)).sameEntries
      (restrictCandidates (Prod.fst ⁻¹' A) p.2) := by
  intro F
  let B : Set (UnitTorus × ℝ) := Prod.fst ⁻¹' A
  let w := restrictCandidates B p.2
  let w' := restrictCandidates Bᶜ (mapCandidates (selectedUnitTorusMark S) p.1)
  let G (c : UnitTorus × ℝ) := c ∈ B ∧ F c
  change (∃ i, F ((restrictCandidates B (appendCandidates (w,w'))).2 i)) ↔ ∃ i, F (w.2 i)
  rw [exists_restrictCandidates_iff]
  change (∃ i, G ((appendCandidates (w,w')).2 i)) ↔ _
  rw [exists_appendCandidates_iff]
  have hInside : (∃ i, G (w.2 i)) ↔ ∃ i, F (w.2 i) := by
    change (∃ i, G ((restrictCandidates B p.2).2 i)) ↔ ∃ i, F ((restrictCandidates B p.2).2 i)
    rw [exists_restrictCandidates_iff,exists_restrictCandidates_iff]
    exact ⟨fun ⟨i,hi,hF⟩ ↦ ⟨i,hi,hF.2⟩,fun ⟨i,hi,hF⟩ ↦ ⟨i,hi,hi,hF⟩⟩
  have hOutside : ¬∃ i, G (w'.2 i) := by
    change ¬∃ i, G ((restrictCandidates Bᶜ (mapCandidates (selectedUnitTorusMark S) p.1)).2 i)
    rw [exists_restrictCandidates_iff]
    exact fun ⟨_,hi,h⟩ ↦ hi h.1
  rw [hInside,or_iff_left hOutside]

/-- Every measurable inside observable invariant under the grouping of
entries is independent of every observable of the original marks. -/
theorem indepFun_physicalRawPoissonResampling_inside
    {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    (A S : Set UnitTorus) (hA : MeasurableSet A) (rate : ℝ≥0)
    (F : UnitTorusCandidate → Y) (G : UnitTorusCandidate → Z) (hF : Measurable F) (hG : Measurable G)
    (hGI : ∀ a b, a.sameEntries b → G a = G b) :
    IndepFun (fun p ↦ F (mapCandidates primaryUnitTorusMark p.1))
      (fun p ↦ G (restrictCandidates (Prod.fst ⁻¹' A) (physicalRawPoissonResampling A S p)))
      ((poissonCandidates unitTorusDoubleMarkedCentreLaw rate).prod
        (poissonCandidates unitTorusMarkedCentreLaw rate)) := by
  let P := poissonCandidates unitTorusDoubleMarkedCentreLaw rate
  let Q := poissonCandidates unitTorusMarkedCentreLaw rate
  let f := F ∘ mapCandidates primaryUnitTorusMark
  let g := G ∘ restrictCandidates (Prod.fst ⁻¹' A)
  have hf : Measurable f := hF.comp (measurePreserving_poisson_doubleMark_primary rate).measurable
  have hg : Measurable g := hG.comp (measurable_restrictCandidates (measurable_fst hA))
  have heq : (fun p : CandidateConfiguration (UnitTorus × (ℝ × ℝ)) × UnitTorusCandidate ↦
      G (restrictCandidates (Prod.fst ⁻¹' A) (physicalRawPoissonResampling A S p))) = g ∘ Prod.snd :=
    funext fun p ↦ hGI _ _ (physicalRawPoissonResampling_inside_sameEntries A S p)
  rw [heq]
  apply (indepFun_iff_map_prod_eq_prod_map_map (hf.comp measurable_fst).aemeasurable
    (hg.comp measurable_snd).aemeasurable).mpr
  change (P.prod Q).map (Prod.map f g) = ((P.prod Q).map (f ∘ Prod.fst)).prod
    ((P.prod Q).map (g ∘ Prod.snd))
  rw [← Measure.map_prod_map _ _ hf hg,← Measure.map_map hf measurable_fst,← Measure.map_map hg measurable_snd,
    Measure.map_fst_prod,Measure.map_snd_prod,measure_univ,measure_univ,one_smul,one_smul]

end FixedMass
