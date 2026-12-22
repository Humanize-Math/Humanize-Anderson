import Critical.CommonKernel
import FixedMass.MicroscopicNoiseLawUniqueness

/-!
The fixed mollifier and the two real parameters determine the law on any
probability space carrying the stated white noise. The change of noise
preserves the finite-cutoff center and the complete filters of choices.
-/
noncomputable section
open PAM4D FixedMass MeasureTheory Filter Topology
open scoped FixedMass
namespace Critical
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : ProbabilityMeasure Ω} {Q : ProbabilityMeasure Ξ}
    (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (V : WhiteNoiseLaw (volume : Measure UnitTorus) (Q : Measure Ξ))

theorem physicalLaw_eq_of_whiteNoiseLaw (i : Cutoff) (c : ℝ) :
    physicalLaw φ W i c = physicalLaw φ V i c := by
  let F := kernel16 ∘ fixedMassInverseVersion 1 zero_lt_one i.strength i.ε (c-1)
  have hF : Measurable F := kernel16_continuous.measurable.comp
    (measurable_fixedMassInverseVersion 1 zero_lt_one i.strength i.ε (c-1))
  have he := congrArg (Measure.map F) (φ.law_sample_eq_of_whiteNoiseLaw W V i.positive)
  rw [Measure.map_map hF (φ.measurable_sample W i.ε),
    Measure.map_map hF (φ.measurable_sample V i.ε)] at he
  apply ProbabilityMeasure.toMeasure_injective
  rw [physicalLaw, physicalLaw, ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map]
  exact he

theorem actual_eq_of_whiteNoiseLaw : actual φ W = actual φ V := by
  funext z
  exact physicalLaw_eq_of_whiteNoiseLaw φ W V z.1 z.2

theorem referenceMass_eq_of_whiteNoiseLaw : referenceMass φ W = referenceMass φ V := by
  funext i
  rw [referenceMass, referenceMass, funext (physicalLaw_eq_of_whiteNoiseLaw φ W V i)]

theorem window_eq_of_whiteNoiseLaw (u : ℝ) (l : Filter ℝ) :
    window φ W u l = window φ V u l := by
  unfold window displacement
  rw [referenceMass_eq_of_whiteNoiseLaw φ W V]

open Set TopologicalSpace in
theorem fourier_separable : SeparableSpace Fourier := by
  let e : HilbertBasis Mode ℂ Fourier := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)
  let F (s : Finset Mode) (a : s → ℂ) : Fourier := ∑ k, a k • e k
  let S := ⋃ s : Finset Mode, range (F s)
  have hs : IsSeparable S := IsSeparable.iUnion fun s => isSeparable_range <|
    continuous_finset_sum _ (fun k _ => (continuous_apply k).smul continuous_const)
  have hd : Dense S := by
    intro x
    apply isClosed_closure.mem_of_tendsto (e.hasSum_repr x)
    refine Eventually.of_forall fun s => subset_closure ?_
    exact mem_iUnion.mpr ⟨s, ⟨fun k => e.repr x k,
      Finset.sum_coe_sort s (fun k => e.repr x k • e k)⟩⟩
  exact hd.isSeparable_iff.mp hs

/-- Weakening in Fourier coordinates loses no information about a law. -/
theorem weaken_injective {s : ℝ} (hs : 0 ≤ s) : Function.Injective (weaken hs) := by
  haveI := fourier_separable
  have h := (lower_continuous hs).measurableEmbedding (lower_inj hs)
  intro μ ν heq
  have he : (weaken hs μ : Measure Fourier) = (weaken hs ν : Measure Fourier) :=
    congrArg (fun ρ : Law => (ρ : Measure Fourier)) heq
  rw [weaken, weaken, ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map] at he
  apply ProbabilityMeasure.toMeasure_injective
  ext S hS
  have hu := congrArg (fun m : Measure Fourier => m (lower hs '' S)) he
  simpa only [h.map_apply, h.injective.preimage_image] using hu

variable {φ W V} {u t : ℝ} {ν ρ : ℝ → Law}

/-- Any two measurable realizations on the two spaces give the same law at
every finite cutoff in the chosen Sobolev order. -/
theorem Realization.law_eq_of_whiteNoiseLaw (r : Realization φ W t) (r' : Realization φ V t) :
    r.law = r'.law := by
  funext z
  rcases le_total t 16 with h | h
  · apply weaken_injective (sub_nonneg.mpr h)
    rw [r.compatible h, r'.compatible h, actual_eq_of_whiteNoiseLaw φ W V]
  · rw [r.law_eq (weakerRealization φ W h), r'.law_eq (weakerRealization φ V h),
      weaker_law, weaker_law, actual_eq_of_whiteNoiseLaw φ W V]

private theorem escape_event_eq (δ : ℝ) (z : Cutoff × ℝ) :
    (P : Measure Ω).real {ω | δ ≤ ‖to94 (kernel φ W z.1 z.2 ω)‖} =
      (actual φ W z : Measure Fourier).real {x | δ ≤ ‖to94 x‖} := by
  have hm : MeasurableSet {x : Fourier | δ ≤ ‖to94 x‖} :=
    measurableSet_le measurable_const (lower_continuous _).norm.measurable
  rw [actual, physicalLaw, ProbabilityMeasure.toMeasure_map, Measure.real, Measure.real,
    Measure.map_apply (kernel_measurable φ W z.1 z.2) hm]
  rfl

theorem WindowLimit.change_noise (h : WindowLimit φ W u ν)
    (V : WhiteNoiseLaw (volume : Measure UnitTorus) (Q : Measure Ξ)) :
    WindowLimit φ V u ν := by
  refine ⟨fun m => ?_, h.nonGaussian, h.distinct, fun δ hδ => ?_, ?_⟩
  · rw [actual_eq_of_whiteNoiseLaw φ V W, window_eq_of_whiteNoiseLaw φ V W]
    exact h.weak m
  · have hh := h.escape δ hδ
    simp only [escape_event_eq, offWindow] at hh ⊢
    rw [actual_eq_of_whiteNoiseLaw φ V W, window_eq_of_whiteNoiseLaw φ V W]
    exact hh
  · filter_upwards [h.centerValid] with i hi
    rw [funext (physicalLaw_eq_of_whiteNoiseLaw φ V W i)]
    exact hi

/-- At fixed mollifier and coupling parameter the entire function of the
limiting mass is independent of the white-noise realization. -/
theorem unique_law_of_whiteNoiseLaw (h : WindowLimit φ W u ν) (h' : WindowLimit φ V u ρ) :
    ν = ρ := unique_law φ V (h.change_noise V) h'

theorem unique_order_law_of_whiteNoiseLaw {m : ℝ} {μ μ' : Law}
    {r : Realization φ W t} {r' : Realization φ V t}
    (h : Tendsto r.law (window φ W u (𝓝 m)) (𝓝 μ))
    (h' : Tendsto r'.law (window φ V u (𝓝 m)) (𝓝 μ')) : μ = μ' := by
  rw [r'.law_eq_of_whiteNoiseLaw r, window_eq_of_whiteNoiseLaw φ V W] at h'
  exact tendsto_nhds_unique h h'

/-- Distinct masses have distinct laws in every topology in which the
physical kernels converge. -/
theorem WindowLimit.injective_in_order (h : WindowLimit φ W u ν) (r : Realization φ W t)
    {μ : ℝ → Law} (hμ : ∀ m, Tendsto r.law (window φ W u (𝓝 m)) (𝓝 (μ m))) :
    Function.Injective μ := by
  rcases le_total t 16 with ht | ht
  · have he (m : ℝ) : weaken (sub_nonneg.mpr ht) (μ m) = ν m := by
      have hh := ((weaken_continuous (sub_nonneg.mpr ht)).tendsto _).comp (hμ m)
      simp only [Function.comp_def, r.compatible ht] at hh
      exact tendsto_nhds_unique hh (h.weak m)
    intro a b hab
    apply h.distinct
    rw [← he a, ← he b, hab]
  · have he (m : ℝ) : μ m = weaken (sub_nonneg.mpr ht) (ν m) := by
      have hh := hμ m
      rw [r.law_eq (weakerRealization φ W ht),
        funext (weaker_law φ W ht)] at hh
      exact tendsto_nhds_unique hh (((weaken_continuous _).tendsto _).comp (h.weak m))
    intro a b hab
    rw [he a, he b] at hab
    exact h.distinct (weaken_injective _ hab)

theorem InOrder.change_noise (h : InOrder φ W u ν t) (ht : 0 < t)
    (V : WhiteNoiseLaw (volume : Measure UnitTorus) (Q : Measure Ξ)) :
    InOrder φ V u ν t := by
  obtain ⟨r,hr⟩ := h
  refine ⟨physicalRealization φ V ht, fun m => ?_⟩
  rw [Realization.law_eq_of_whiteNoiseLaw (physicalRealization φ V ht) r,
    window_eq_of_whiteNoiseLaw φ V W]
  exact hr m

theorem Theorem11.change_noise (h : Theorem11 φ W u)
    (V : WhiteNoiseLaw (volume : Measure UnitTorus) (Q : Measure Ξ)) :
    Theorem11 φ V u := by
  obtain ⟨ν,hν,h⟩ := h
  exact ⟨ν,hν.change_noise V,fun t ht => (h t ht).change_noise ht V⟩

end Critical
