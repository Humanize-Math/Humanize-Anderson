import FixedMass.ScreeningRareSupport

/-! Resampling the exterior of a marked Poisson configuration. Formulas
for screening use the candidate entries and are invariant under grouping
the inside entries before the outside entries. -/

open Function MeasureTheory ProbabilityTheory Set
open scoped NNReal

noncomputable section
namespace FixedMass

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

def appendCandidates (p : CandidateConfiguration X × CandidateConfiguration X) : CandidateConfiguration X :=
  candidateMk (p.1.1 + p.2.1) (Fin.append p.1.2 p.2.2)

theorem measurable_appendCandidates (x₀ : X) : Measurable (appendCandidates (X := X)) := by
  let Z := CandidateConfiguration X × CandidateConfiguration X
  let f (n m : ℕ) (p : Z) :=
    candidateMk (n + m) (Fin.append (fun j : Fin n ↦ candidateAt x₀ j p.1)
      (fun j : Fin m ↦ candidateAt x₀ j p.2))
  have hf (n m : ℕ) : Measurable (f n m) := by
    apply (measurable_candidate_mk _).comp
    apply measurable_pi_lambda
    intro j
    refine Fin.addCases (fun k ↦ ?_) (fun k ↦ ?_) j
    · simpa only [Fin.append_left] using (measurable_candidateAt x₀ k).comp measurable_fst
    · simpa only [Fin.append_right] using (measurable_candidateAt x₀ k).comp measurable_snd
  have hEq (p : Z) : appendCandidates p = f p.1.1 p.2.1 p := by
    have h₁ (j : Fin p.1.1) : candidateAt x₀ j p.1 = p.1.2 j := by
      simp [candidateAt,j.isLt]
    have h₂ (j : Fin p.2.1) : candidateAt x₀ j p.2 = p.2.2 j := by
      simp [candidateAt,j.isLt]
    simp only [appendCandidates, f, h₁, h₂]
  intro S hS
  have hPreimage : appendCandidates ⁻¹' S = ⋃ n : ℕ, ⋃ m : ℕ,
      ({p : Z | p.1.1 = n} ∩ {p : Z | p.2.1 = m}) ∩ (f n m ⁻¹' S) := by
    ext p
    simp only [mem_preimage,mem_iUnion,mem_inter_iff,mem_setOf_eq,hEq]
    constructor
    · exact fun h ↦ ⟨p.1.1,p.2.1,⟨rfl,rfl⟩,h⟩
    · rintro ⟨n,m,⟨hn,hm⟩,h⟩
      rwa [hn,hm]
  rw [hPreimage]
  exact MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun m ↦
    (((measurable_candidate_length.comp measurable_fst) (measurableSet_singleton n)).inter
      ((measurable_candidate_length.comp measurable_snd) (measurableSet_singleton m))).inter (hf n m hS)

omit [MeasurableSpace X] in
theorem exists_appendCandidates_iff (w v : CandidateConfiguration X) (p : X → Prop) :
    (∃ i : Fin (appendCandidates (w,v)).1, p ((appendCandidates (w,v)).2 i)) ↔
      (∃ i : Fin w.1, p (w.2 i)) ∨ ∃ i : Fin v.1, p (v.2 i) := by
  change (∃ i : Fin (w.1 + v.1), p (Fin.append w.2 v.2 i)) ↔ _
  constructor
  · rintro ⟨i,hi⟩
    refine Fin.addCases (fun j hj ↦ Or.inl ⟨j,?_⟩) (fun j hj ↦ Or.inr ⟨j,?_⟩) i hi
    · simpa only [Fin.append_left] using hj
    · simpa only [Fin.append_right] using hj
  · rintro (⟨i,hi⟩ | ⟨i,hi⟩)
    · exact ⟨Fin.castAdd _ i,by simpa only [Fin.append_left] using hi⟩
    · exact ⟨Fin.natAdd _ i,by simpa only [Fin.append_right] using hi⟩

omit [MeasurableSpace X] in
theorem exists_groupedCandidates_iff (A : Set X) (w : CandidateConfiguration X) (p : X → Prop) :
    (∃ i, p ((appendCandidates (restrictCandidates A w,restrictCandidates Aᶜ w)).2 i)) ↔
      ∃ i, p (w.2 i) := by
  rw [exists_appendCandidates_iff, exists_restrictCandidates_iff, exists_restrictCandidates_iff]
  constructor
  · rintro (⟨i,_,hi⟩ | ⟨i,_,hi⟩) <;> exact ⟨i,hi⟩
  · rintro ⟨i,hi⟩
    by_cases h : w.2 i ∈ A
    · exact Or.inl ⟨i,h,hi⟩
    · exact Or.inr ⟨i,h,hi⟩

omit [MeasurableSpace X] in
theorem CandidateConfiguration.sameEntries.restrict {w v : CandidateConfiguration X}
    (h : w.sameEntries v) (D : Set X) :
    (restrictCandidates D w).sameEntries (restrictCandidates D v) := by
  intro p
  rw [exists_restrictCandidates_iff _ _ p,exists_restrictCandidates_iff _ _ p]
  exact h (fun x ↦ x ∈ D ∧ p x)

omit [MeasurableSpace X] in
/-- Candidate predicates in a retained subregion are independent of
the replacement exterior list, including its length. -/
theorem sameEntries_restrict_groupedCandidates_of_subset
    {D A : Set X} (hDA : D ⊆ A) (w v : CandidateConfiguration X) :
    (restrictCandidates D (appendCandidates (restrictCandidates A w,restrictCandidates Aᶜ v))).sameEntries
      (restrictCandidates D w) := by
  intro p
  rw [exists_restrictCandidates_iff _ _ p,exists_restrictCandidates_iff _ _ p]
  rw [exists_appendCandidates_iff (restrictCandidates A w) (restrictCandidates Aᶜ v)
    (fun x ↦ x ∈ D ∧ p x)]
  rw [exists_restrictCandidates_iff A w (fun x ↦ x ∈ D ∧ p x),
    exists_restrictCandidates_iff Aᶜ v (fun x ↦ x ∈ D ∧ p x)]
  constructor
  · rintro (⟨i,_,hD,hp⟩ | ⟨i,hA,hD,_⟩)
    · exact ⟨i,hD,hp⟩
    · exact (hA (hDA hD)).elim
  · rintro ⟨i,hD,hp⟩
    exact Or.inl ⟨i,hDA hD,hD,hp⟩

/-- The regional lists from independent Poisson draws have the same joint
law as the two corresponding regional lists from one draw. -/
theorem law_resample_poisson_outside_grouped (x₀ : X) (μ : Measure X) [IsProbabilityMeasure μ]
    (r : ℝ≥0) (A : Set X) (hA : MeasurableSet A)
    (F : CandidateConfiguration X → Y) (hF : Measurable F) :
    let ν := poissonCandidates μ r
    (ν.prod ν).map (fun p ↦ F (appendCandidates (restrictCandidates A p.1,restrictCandidates Aᶜ p.2))) =
      ν.map (fun p ↦ F (appendCandidates (restrictCandidates A p,restrictCandidates Aᶜ p))) := by
  intro ν
  let g := restrictCandidates A
  let h := restrictCandidates Aᶜ
  let G := F ∘ appendCandidates
  have hg : Measurable g := measurable_restrictCandidates hA
  have hh : Measurable h := measurable_restrictCandidates hA.compl
  have hG : Measurable G := hF.comp (measurable_appendCandidates x₀)
  have hInd := (indepFun_iff_map_prod_eq_prod_map_map hg.aemeasurable hh.aemeasurable).mp
    (indepFun_restrictCandidates_compl μ r hA)
  change (ν.prod ν).map (G ∘ Prod.map g h) = _
  rw [← Measure.map_map hG (hg.prodMap hh), ← Measure.map_prod_map _ _ hg hh, ← hInd,
    Measure.map_map hG (hg.prodMk hh)] <;> rfl

/-- Replace the exterior by an independent Poisson draw. Any measurable
observable invariant under reordering into regional lists has its original law. -/
theorem law_resample_poisson_outside (x₀ : X) (μ : Measure X) [IsProbabilityMeasure μ]
    (r : ℝ≥0) (A : Set X) (hA : MeasurableSet A)
    (F : CandidateConfiguration X → Y) (hF : Measurable F)
    (hGroup : ∀ w, F (appendCandidates (restrictCandidates A w,restrictCandidates Aᶜ w)) = F w) :
    let ν := poissonCandidates μ r
    (ν.prod ν).map (fun p ↦ F (appendCandidates (restrictCandidates A p.1,restrictCandidates Aᶜ p.2))) =
      ν.map F := by
  intro ν
  rw [law_resample_poisson_outside_grouped x₀ μ r A hA F hF,funext hGroup]

end FixedMass
