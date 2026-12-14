import FixedMass.PoissonCandidateRestriction
import FixedMass.RegionalGaussianIndependence

/-! Independence of jointly observed white-noise data and marked
Poisson restrictions in disjoint spatial regions. -/

open Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped NNReal

noncomputable section
namespace FixedMass

private theorem measurePreserving_prodMap_probability
    {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ]
    {μ : Measure α} {ν : Measure β} {μ' : Measure γ} {ν' : Measure δ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ'] [IsProbabilityMeasure ν']
    {f : α → γ} {g : β → δ} (hf : MeasurePreserving f μ μ') (hg : MeasurePreserving g ν ν') :
    MeasurePreserving (Prod.map f g) (μ.prod ν) (μ'.prod ν') where
  measurable := hf.measurable.prodMap hg.measurable
  map_eq := by
    rw [← Measure.map_prod_map _ _ hf.measurable hg.measurable, hf.map_eq, hg.map_eq]

theorem measurePreserving_regroup_independent_pairs
    {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    (μa : Measure A) (μb : Measure B) (μc : Measure C) (μd : Measure D)
    [IsProbabilityMeasure μa] [IsProbabilityMeasure μb] [IsProbabilityMeasure μc] [IsProbabilityMeasure μd] :
    MeasurePreserving (fun p : (A × B) × (C × D) ↦ ((p.1.1,p.2.1),(p.1.2,p.2.2)))
      ((μa.prod μb).prod (μc.prod μd)) ((μa.prod μc).prod (μb.prod μd)) := by
  have h₁ := measurePreserving_prodAssoc μa μb (μc.prod μd)
  have h₂ := measurePreserving_prodMap_probability (MeasurePreserving.id μa)
    ((measurePreserving_prodAssoc μb μc μd).symm _)
  have h₃ := measurePreserving_prodMap_probability (MeasurePreserving.id μa)
    (measurePreserving_prodMap_probability
      (Measure.measurePreserving_swap (μ := μb) (ν := μc)) (MeasurePreserving.id μd))
  have h₄ := measurePreserving_prodMap_probability (MeasurePreserving.id μa)
    (measurePreserving_prodAssoc μc μb μd)
  have h₅ := (measurePreserving_prodAssoc μa μc (μb.prod μd)).symm _
  exact h₅.comp (h₄.comp (h₃.comp (h₂.comp h₁)))

/-- Take one independent pair from each of two independent source
spaces and form an independent pair of combined regional data. The
two regions can have different data types. -/
theorem indepFun_prodIndependentPairs
    {Ω Ξ A B C D : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    {P : Measure Ω} {Q : Measure Ξ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {fA : Ω → A} {fB : Ω → B} {fC : Ξ → C} {fD : Ξ → D}
    (ha : Measurable fA) (hb : Measurable fB) (hc : Measurable fC) (hd : Measurable fD)
    (hAB : IndepFun fA fB P) (hCD : IndepFun fC fD Q) :
    IndepFun (fun p : Ω × Ξ ↦ (fA p.1,fC p.2)) (fun p : Ω × Ξ ↦ (fB p.1,fD p.2))
      (P.prod Q) := by
  let F (ω : Ω) := (fA ω,fB ω)
  let G (ω : Ξ) := (fC ω,fD ω)
  let S (p : (A × B) × (C × D)) := ((p.1.1,p.2.1),(p.1.2,p.2.2))
  have hF : Measurable F := ha.prodMk hb
  have hG : Measurable G := hc.prodMk hd
  have hP := (indepFun_iff_map_prod_eq_prod_map_map ha.aemeasurable hb.aemeasurable).mp hAB
  have hQ := (indepFun_iff_map_prod_eq_prod_map_map hc.aemeasurable hd.aemeasurable).mp hCD
  letI : IsProbabilityMeasure (P.map fA) := isProbabilityMeasure_map ha.aemeasurable
  letI : IsProbabilityMeasure (P.map fB) := isProbabilityMeasure_map hb.aemeasurable
  letI : IsProbabilityMeasure (Q.map fC) := isProbabilityMeasure_map hc.aemeasurable
  letI : IsProbabilityMeasure (Q.map fD) := isProbabilityMeasure_map hd.aemeasurable
  have hS : MeasurePreserving S (((P.map fA).prod (P.map fB)).prod ((Q.map fC).prod (Q.map fD)))
      (((P.map fA).prod (Q.map fC)).prod ((P.map fB).prod (Q.map fD))) :=
    measurePreserving_regroup_independent_pairs _ _ _ _
  apply (indepFun_iff_map_prod_eq_prod_map_map (ha.prodMap hc).aemeasurable
    (hb.prodMap hd).aemeasurable).mpr
  change (P.prod Q).map (S ∘ Prod.map F G) =
    ((P.prod Q).map (Prod.map fA fC)).prod ((P.prod Q).map (Prod.map fB fD))
  rw [← Measure.map_map hS.measurable (hF.prodMap hG), ← Measure.map_prod_map _ _ hF hG,
    show P.map F = _ from hP, show Q.map G = _ from hQ, hS.map_eq,
    ← Measure.map_prod_map _ _ ha hc, ← Measure.map_prod_map _ _ hb hd]

/-- The two independent data sets consist of all regional white-noise
tests and all candidates whose centres lie in the same region.
Candidate marks are included in each retained configuration. -/
theorem whiteNoise_markedPoisson_disjoint_regions
    {Ω I J : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {A B : Set UnitTorus} (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : Disjoint A B)
    (f : I → RealTorusL2) (g : J → RealTorusL2)
    (hf : ∀ i, ∀ᵐ x ∂(volume : Measure UnitTorus), x ∉ A → f i x = 0)
    (hg : ∀ j, ∀ᵐ x ∂(volume : Measure UnitTorus), x ∉ B → g j x = 0) (r : ℝ≥0) :
    IndepFun
      (fun p : Ω × UnitTorusCandidate ↦
        ((fun i ↦ W.evaluate (f i) p.1), restrictCandidates (A ×ˢ Set.univ) p.2))
      (fun p : Ω × UnitTorusCandidate ↦
        ((fun j ↦ W.evaluate (g j) p.1), restrictCandidates (B ×ˢ Set.univ) p.2))
      (P.prod (poissonCandidates unitTorusMarkedCentreLaw r)) := by
  have hAB' : Disjoint (A ×ˢ (Set.univ : Set ℝ)) (B ×ˢ Set.univ) := by
    apply Set.disjoint_left.mpr
    intro p hp hq
    exact Set.disjoint_left.mp hAB hp.1 hq.1
  exact indepFun_prodIndependentPairs
    (measurable_pi_lambda _ fun i ↦ W.measurable_evaluate (f i))
    (measurable_pi_lambda _ fun j ↦ W.measurable_evaluate (g j))
    (measurable_restrictCandidates (hA.prod MeasurableSet.univ))
    (measurable_restrictCandidates (hB.prod MeasurableSet.univ))
    (whiteNoise_disjoint_region_data W f g hAB hf hg)
    (indepFun_restrictCandidates_disjoint unitTorusMarkedCentreLaw r
      (hA.prod MeasurableSet.univ) (hB.prod MeasurableSet.univ) hAB')

private theorem indepFun_comp_measurePreserving_probability
    {Ω Ξ A B : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [MeasurableSpace A] [MeasurableSpace B]
    {P : Measure Ω} {Q : Measure Ξ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {f : Ξ → A} {g : Ξ → B} {ξ : Ω → Ξ}
    (hf : Measurable f) (hg : Measurable g) (h : IndepFun f g Q)
    (hξ : MeasurePreserving ξ P Q) :
    IndepFun (f ∘ ξ) (g ∘ ξ) P := by
  have hJoint := (indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable).mp h
  apply (indepFun_iff_map_prod_eq_prod_map_map
    (hf.comp hξ.measurable).aemeasurable (hg.comp hξ.measurable).aemeasurable).mpr
  change P.map ((fun z ↦ (f z,g z)) ∘ ξ) = _
  rw [← Measure.map_map (hf.prodMk hg) hξ.measurable,
    ← Measure.map_map hf hξ.measurable, ← Measure.map_map hg hξ.measurable, hξ.map_eq]
  exact hJoint

private theorem measurable_fin_cons {A : Type*} [MeasurableSpace A] {n : ℕ} :
    Measurable (fun p : A × (Fin n → A) ↦ @Fin.cons n (fun _ ↦ A) p.1 p.2) := by
  apply measurable_pi_lambda
  intro i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · exact measurable_fst
  · change Measurable (fun p : A × (Fin n → A) ↦ p.2 j)
    exact (measurable_pi_apply j).comp measurable_snd

/-- In a product of finitely many independent sources, the complete
lists of two independent region statistics remain independent. -/
theorem indepFun_finPi_independentPairs
    {Ω A B : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
    {n : ℕ} (μ : Fin n → Measure Ω) (hμ : ∀ i, IsProbabilityMeasure (μ i))
    (f : Fin n → Ω → A) (g : Fin n → Ω → B)
    (hf : ∀ i, Measurable (f i)) (hg : ∀ i, Measurable (g i))
    (h : ∀ i, IndepFun (f i) (g i) (μ i)) :
    IndepFun (fun w i ↦ f i (w i)) (fun w i ↦ g i (w i)) (Measure.pi μ) := by
  induction n with
  | zero =>
    letI : ∀ i, IsProbabilityMeasure (μ i) := hμ
    apply indepFun_iff_measure_inter_preimage_eq_mul.mpr
    intro S T _ _
    let a : Fin 0 → A := Fin.elim0
    let b : Fin 0 → B := Fin.elim0
    have hF : (fun w i ↦ f i (w i)) = fun _ : Fin 0 → Ω ↦ a :=
      funext fun _ ↦ Subsingleton.elim _ _
    have hG : (fun w i ↦ g i (w i)) = fun _ : Fin 0 → Ω ↦ b :=
      funext fun _ ↦ Subsingleton.elim _ _
    rw [hF, hG]
    by_cases hS : a ∈ S <;> by_cases hT : b ∈ T <;> simp [hS, hT, preimage_const]
  | succ n ih =>
    letI : ∀ i, IsProbabilityMeasure (μ i) := hμ
    let ν (j : Fin n) := μ j.succ
    let F (w : Fin n → Ω) (j : Fin n) := f j.succ (w j)
    let G (w : Fin n → Ω) (j : Fin n) := g j.succ (w j)
    letI : ∀ j, IsProbabilityMeasure (ν j) := fun j ↦ hμ j.succ
    have hF : Measurable F := measurable_pi_lambda _ fun j ↦ (hf j.succ).comp (measurable_pi_apply _)
    have hG : Measurable G := measurable_pi_lambda _ fun j ↦ (hg j.succ).comp (measurable_pi_apply _)
    have ht : IndepFun F G (Measure.pi ν) :=
      ih ν (fun j ↦ hμ j.succ) (fun j ↦ f j.succ) (fun j ↦ g j.succ)
        (fun j ↦ hf j.succ) (fun j ↦ hg j.succ) (fun j ↦ h j.succ)
    have hp := indepFun_prodIndependentPairs (hf 0) (hg 0) hF hG (h 0) ht
    have hp' := hp.comp measurable_fin_cons measurable_fin_cons
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Ω) 0
    have he : MeasurePreserving e (Measure.pi μ) ((μ 0).prod (Measure.pi ν)) := by
      simpa only [e, ν, Fin.succAbove_zero] using
        measurePreserving_piFinSuccAbove μ (0 : Fin (n + 1))
    have hOut := indepFun_comp_measurePreserving_probability
      (measurable_fin_cons.comp ((hf 0).prodMap hF))
      (measurable_fin_cons.comp ((hg 0).prodMap hG)) hp' he
    convert hOut using 1
    all_goals
      funext w i
      refine Fin.cases ?_ (fun j ↦ ?_) i <;>
        simp [e, F, G, Function.comp_def, Fin.succAbove_zero, Fin.tail]

/-- The marked candidate restrictions inside any Borel region and
outside it are independent across the entire finite Poisson schedule. -/
theorem indepFun_markedCandidateSchedule_disjoint {n : ℕ}
    (L : ℝ) (q : Fin n → ScreeningRadius) (A B : Fin n → Set UnitTorus)
    (hA : ∀ i, MeasurableSet (A i)) (hB : ∀ i, MeasurableSet (B i))
    (hDis : ∀ i, Disjoint (A i) (B i)) :
    IndepFun (fun (w : Fin n → UnitTorusCandidate) i ↦ restrictCandidates (A i ×ˢ Set.univ) (w i))
      (fun (w : Fin n → UnitTorusCandidate) i ↦ restrictCandidates (B i ×ˢ Set.univ) (w i))
      (Measure.pi fun i ↦ poissonCandidates unitTorusMarkedCentreLaw ((q i).poissonRate L)) := by
  apply indepFun_finPi_independentPairs
  · intro i
    infer_instance
  · intro i
    exact measurable_restrictCandidates ((hA i).prod MeasurableSet.univ)
  · intro i
    exact measurable_restrictCandidates ((hB i).prod MeasurableSet.univ)
  · intro i
    apply indepFun_restrictCandidates_disjoint _ _ ((hA i).prod MeasurableSet.univ)
      ((hB i).prod MeasurableSet.univ)
    exact Set.disjoint_left.mpr fun p hp hq ↦ Set.disjoint_left.mp (hDis i) hp.1 hq.1

/-- In the actual screening probability space, two disjoint regional
views are independent even when their candidate regions vary across
the finitely many scales. -/
theorem whiteNoise_markedCandidateSchedule_disjoint_regions
    {Ω I J : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {A B : Set UnitTorus} (hAB : Disjoint A B)
    (f : I → RealTorusL2) (g : J → RealTorusL2)
    (hf : ∀ i, ∀ᵐ x ∂(volume : Measure UnitTorus), x ∉ A → f i x = 0)
    (hg : ∀ j, ∀ᵐ x ∂(volume : Measure UnitTorus), x ∉ B → g j x = 0)
    {n : ℕ} (L : ℝ) (q : Fin n → ScreeningRadius)
    (C D : Fin n → Set UnitTorus) (hC : ∀ i, MeasurableSet (C i))
    (hD : ∀ i, MeasurableSet (D i)) (hCD : ∀ i, Disjoint (C i) (D i)) :
    IndepFun
      (fun p : Ω × (Fin n → UnitTorusCandidate) ↦
        ((fun i ↦ W.evaluate (f i) p.1),
          (fun i ↦ restrictCandidates (C i ×ˢ Set.univ) (p.2 i))))
      (fun p : Ω × (Fin n → UnitTorusCandidate) ↦
        ((fun j ↦ W.evaluate (g j) p.1),
          (fun i ↦ restrictCandidates (D i ×ˢ Set.univ) (p.2 i))))
      (physicalScreeningProductLaw P L q) := by
  let ν (i : Fin n) := poissonCandidates unitTorusMarkedCentreLaw ((q i).poissonRate L)
  letI : ∀ i : Fin n, IsProbabilityMeasure (ν i) :=
    fun i ↦ poissonCandidates_isProbabilityMeasure unitTorusMarkedCentreLaw ((q i).poissonRate L)
  letI : IsProbabilityMeasure (Measure.pi ν) := Measure.pi.instIsProbabilityMeasure ν
  exact indepFun_prodIndependentPairs
    (measurable_pi_lambda _ fun i ↦ W.measurable_evaluate (f i))
    (measurable_pi_lambda _ fun j ↦ W.measurable_evaluate (g j))
    (measurable_pi_lambda _ fun i ↦
      (measurable_restrictCandidates ((hC i).prod MeasurableSet.univ)).comp (measurable_pi_apply i))
    (measurable_pi_lambda _ fun i ↦
      (measurable_restrictCandidates ((hD i).prod MeasurableSet.univ)).comp (measurable_pi_apply i))
    (whiteNoise_disjoint_region_data W f g hAB hf hg)
    (indepFun_markedCandidateSchedule_disjoint L q C D hC hD hCD)

end FixedMass
