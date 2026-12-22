import Critical.AnnulusFreePalette

/-! Independence on arbitrary disjoint sets of noise coordinates suffices.
Neither the variables nor the sets are required to be identically distributed. -/
noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory ProbabilityTheory
open scoped ENNReal
set_option maxHeartbeats 370000

variable {Ω ι κ X ζ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {F : ι → Ω → ℝ} {G : κ → Ω → ℝ} {B C D : ℝ} {K : ℕ}

structure Regions (X : Type*) (μ : Measure Ω) where
  info : Set X → MeasurableSpace Ω
  mono : Monotone info
  sep : ∀ {U V}, Disjoint U V → ∀ A B : Set Ω, MeasurableSet[info U] A →
    MeasurableSet[info V] B → μ (A ∩ B) = μ A * μ B

variable [IsProbabilityMeasure μ] (r : Regions X μ)

theorem Regions.independent {U : ι → Set X}
    (hu : Pairwise (fun i j => Disjoint (U i) (U j)))
    (hf : ∀ i, Measurable[r.info (U i)] (F i)) : iIndepFun F μ := by
  classical
  refine iIndepFun_iff_measure_inter_preimage_eq_mul.mpr ?_
  intro s T hT
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    let V := ⋃ i ∈ t, U i
    have hd : Disjoint (U a) V := by
      simp only [V,Set.disjoint_iUnion_right]
      exact fun i hi => hu (fun he => ha (he.symm ▸ hi))
    have h₁ : MeasurableSet[r.info (U a)] (F a ⁻¹' T a) :=
      hT a (Finset.mem_insert_self _ _) |>.preimage (hf a)
    have h₂ : MeasurableSet[r.info V] (⋂ i ∈ t, F i ⁻¹' T i) := by
      apply MeasurableSet.biInter t.countable_toSet
      intro i hi
      have hs : U i ⊆ V := fun _ hx => Set.mem_iUnion₂.mpr ⟨i,hi,hx⟩
      exact (hT i (Finset.mem_insert_of_mem hi)).preimage ((hf i).mono (r.mono hs) le_rfl)
    rw [Finset.set_biInter_insert,Finset.prod_insert ha,r.sep hd _ _ h₁ h₂,
      ih (fun i hi => hT i (Finset.mem_insert_of_mem hi))]

theorem Regions.sides {U : ι → Set X} {V : κ → Set X}
    (hF : ∀ i, Measurable[r.info (U i)] (F i))
    (hG : ∀ j, Measurable[r.info (V j)] (G j))
    {s : Finset ι} {t : Finset κ}
    (hl : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (U i) (U j))
    (hr : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → Disjoint (V i) (V j))
    (hc : ∀ i ∈ s, ∀ j ∈ t, Disjoint (U i) (V j)) :
    iIndepFun (both s t F G) μ := by
  let W : s ⊕ t → Set X := Sum.elim (fun i => U i.1) (fun j => V j.1)
  apply r.independent (U:=W)
  · rintro (i|i) (j|j) hij
    · exact hl i.1 i.2 j.1 j.2 (fun h => hij (congrArg Sum.inl (Subtype.ext h)))
    · exact hc i.1 i.2 j.1 j.2
    · exact (hc j.1 j.2 i.1 i.2).symm
    exact hr i.1 i.2 j.1 j.2 (fun h => hij (congrArg Sum.inr (Subtype.ext h)))
  rintro (i|j)
  · exact hF i.1
  exact hG j.1

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  {s : Finset ι} {t : Finset κ} {u : ι → Finset ζ} {v : κ → Finset ζ}
  {U : ι → Set X} {V : κ → Set X}

theorem Regions.single_sum (hf : Centered μ F B) (hb : 0 ≤ B) (hd : 0 ≤ D)
    (a : ι → ℝ) (c : ι → α) (ha : (∑ i ∈ s, a i^2) ≤ D^2)
    (hF : ∀ i, Measurable[r.info (U i)] (F i))
    (hl : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → c i = c j → Disjoint (U i) (U j)) :
    eLpNorm (linear s a F) 128 μ ≤ ENNReal.ofReal ((Fintype.card α:ℝ)*(16*B*D)) := by
  refine linear_colors hf hb hd a c ha ?_
  intro w
  refine r.independent (U:=fun i => U i.1) ?_ (fun _ => hF _)
  intro i j hij
  obtain ⟨hi,hi'⟩ := Finset.mem_filter.mp i.property
  obtain ⟨hj,hj'⟩ := Finset.mem_filter.mp j.property
  exact hl _ hi _ hj (fun h => hij (Subtype.ext h)) (hi'.trans hj'.symm)

theorem Regions.pair_sum (hf : Centered μ F B) (hg : Centered μ G C)
    (hb : 0 ≤ B) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (a : ι → κ → ℝ) (c : ι → α) (d : κ → β)
    (hF : ∀ i, Measurable[r.info (U i)] (F i))
    (hG : ∀ j, Measurable[r.info (V j)] (G j))
    (hl : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → c i = c j → Disjoint (U i) (U j))
    (hr : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → d i = d j → Disjoint (V i) (V j))
    (hu : ∀ i ∈ s, (u i).card ≤ K) (hv : ∀ j ∈ t, (v j).card ≤ K)
    (ht : ∀ i ∈ s, ∀ j ∈ t, Disjoint (u i) (v j) → Disjoint (U i) (V j))
    (ha : (∑ i ∈ s, ∑ j ∈ t, a i j ^ 2) ≤ D ^ 2)
    (he : ∀ i ∈ s, ∀ j ∈ t, a i j ≠ 0 → Disjoint (u i) (v j)) :
    eLpNorm (array s t a F G) 128 μ ≤ ENNReal.ofReal
      ((Fintype.card α:ℝ)*((Fintype.card β:ℝ)*(254*B*C*(2^(K+K)*D)))) := by
  refine array_colors hf hg hb hc hd a c d hu hv ha he ?_
  intro b e s' hs t' ht' hdis
  refine r.sides hF hG ?_ ?_ ?_
  · intro i hi j hj hij
    obtain ⟨hi,hi'⟩ := Finset.mem_filter.mp (hs hi)
    obtain ⟨hj,hj'⟩ := Finset.mem_filter.mp (hs hj)
    exact hl i hi j hj hij (hi'.trans hj'.symm)
  · intro i hi j hj hij
    obtain ⟨hi,hi'⟩ := Finset.mem_filter.mp (ht' hi)
    obtain ⟨hj,hj'⟩ := Finset.mem_filter.mp (ht' hj)
    exact hr i hi j hj hij (hi'.trans hj'.symm)
  intro i hi j hj
  exact ht i (Finset.mem_filter.mp (hs hi)).1 j (Finset.mem_filter.mp (ht' hj)).1 (hdis i hi j hj)

end Critical.Tangent.FreeSum
