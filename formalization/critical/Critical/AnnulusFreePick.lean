import Critical.AnnulusFreeBeams

/-! A finite choice of probes for each pair of torus arguments preserves
both ambient measurability and measurability in any prescribed local field. -/
noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory PAM4D FixedMass Set Filter Topology Metric
open scoped FixedMass InnerProductSpace Classical
local instance whirlFinitePickFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {X Ω ι E : Type*} [mX : MeasurableSpace X] [mΩ : MeasurableSpace Ω]
  [Fintype ι] [NormedAddCommGroup E]

theorem selected_meas {tag : X → ι} (ht : ∀ i, MeasurableSet {x | tag x = i})
    {F : ι → Ω → E} (h : ∀ i, StronglyMeasurable (F i)) :
    StronglyMeasurable (fun z : X × Ω => F (tag z.1) z.2) := by
  let V (i : ι) := (Prod.fst : X × Ω → X) ⁻¹' {x | tag x = i}
  have hw (i : ι) : StronglyMeasurable ((V i).indicator (fun z => F i z.2)) :=
    ((h i).comp_measurable measurable_snd).indicator ((ht i).preimage measurable_fst)
  have he : (fun z : X × Ω => F (tag z.1) z.2) =
      fun z => ∑ i, (V i).indicator (fun z => F i z.2) z := by
    funext z
    rw [Finset.sum_eq_single (tag z.1)]
    · rw [indicator_of_mem (show z ∈ V (tag z.1) from rfl)]
    · exact fun i _ hi => indicator_of_not_mem (show z ∉ V i from Ne.symm hi) _
    · simp
  rw [he]
  exact Finset.stronglyMeasurable_sum _ fun i _ => hw i

theorem selected_integrable {μ : Measure X} [IsFiniteMeasure μ]
    {tag : X → ι} (ht : ∀ i, MeasurableSet {x | tag x = i})
    (F : ι → E) : Integrable (fun x => F (tag x)) μ := by
  have he : (fun x => F (tag x)) =
      fun x => ∑ i, {y | tag y = i}.indicator (fun _ => F i) x := by
    funext x
    rw [Finset.sum_eq_single (tag x)]
    · rw [indicator_of_mem (show x ∈ {y | tag y = tag x} from rfl)]
    · exact fun i _ hi => indicator_of_not_mem (show x ∉ {y | tag y = i} from Ne.symm hi) _
    · simp
  rw [he]
  exact integrable_finset_sum _ (fun i _ => (integrable_const _).indicator (ht i))

private theorem assign_cover [Nonempty X] (U : X → Set X) (hu : ∀ i, MeasurableSet (U i))
    (s : Finset X) :
    ∃ k : X → X, (∀ i, MeasurableSet {x | k x = i}) ∧
      ∀ x, (∃ i ∈ s, x ∈ U i) → k x ∈ s ∧ x ∈ U (k x) := by
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨a⟩ := ‹Nonempty X›
    refine ⟨fun _ => a, ?_, by simp⟩
    intro i
    by_cases h : a = i <;> simp [h]
  | insert a s _ ih =>
    obtain ⟨k,hk,hb⟩ := ih
    refine ⟨fun x => if x ∈ U a then a else k x,?_,?_⟩
    · intro i
      by_cases h : a = i
      · subst i
        convert (hu a).union (hk a) using 1
        ext x
        by_cases hx : x ∈ U a <;> simp [hx]
      convert (hu a).compl.inter (hk i) using 1
      ext x
      by_cases hx : x ∈ U a <;> simp [hx,h]
    intro x h
    dsimp only
    split
    · exact ⟨Finset.mem_insert_self _ _,by assumption⟩
    rename_i hx
    obtain ⟨i,hi,hu'⟩ := h
    have hh := hb x ⟨i,(Finset.mem_insert.mp hi).resolve_left (by rintro rfl; contradiction),hu'⟩
    exact ⟨Finset.mem_insert_of_mem hh.1,hh.2⟩

theorem finite_selection [TopologicalSpace X] [OpensMeasurableSpace X] [CompactSpace X]
    [Nonempty X] {Y : Type*} (P : X → Y → Prop)
    (h : ∀ t, ∃ y, ∀ᶠ u in 𝓝 t, P u y) :
    ∃ (s : Finset X) (k : X → s) (f : s → Y),
      (∀ i, MeasurableSet {t | k t = i}) ∧ ∀ t, P t (f (k t)) := by
  choose f hf using h
  choose U hu ho hx using fun t => mem_nhds_iff.mp (hf t : {u | P u (f t)} ∈ 𝓝 t)
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U ho
    (fun t _ => mem_iUnion.mpr ⟨t,hx t⟩)
  obtain ⟨k,hk,hb⟩ := assign_cover U (fun i => (ho i).measurableSet) s
  have he (t : X) := hb t (by simpa only [mem_iUnion,exists_prop] using hs (mem_univ t))
  refine ⟨s,fun t => ⟨k t,(he t).1⟩,fun i => f i.1,?_,fun t => hu (k t) (he t).2⟩
  intro i
  convert hk i.val using 1
  ext t
  exact Subtype.ext_iff

local instance whirlFinitePickVolume :
    IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩

theorem patch_positive {t ℓ : ℝ} (ht : 0 < t) (hℓ : 0 < ℓ) :
    0 < ((volume : Measure UnitTorus).prod volume).real (patch t ℓ 0) := by
  let V := {u : UnitTorus × UnitTorus | dist u.1 0 < t/2 ∧ dist u.1 u.2 < ℓ*t}
  have hv : IsOpen V :=
    (isOpen_lt (continuous_fst.dist continuous_const) continuous_const).inter
      (isOpen_lt (continuous_fst.dist continuous_snd) continuous_const)
  have he : V.Nonempty := by
    refine ⟨(0,0),?_⟩
    simp only [V,mem_setOf_eq,dist_self]
    exact ⟨by positivity,by positivity⟩
  have hs : V ⊆ patch t ℓ 0 := fun _ h => ⟨h.1,h.2.le⟩
  exact lt_of_lt_of_le (ENNReal.toReal_pos (hv.measure_pos _ he).ne'
    (measure_ne_top _ _)) (measureReal_mono hs)

end Critical.Tangent.FreeSum
