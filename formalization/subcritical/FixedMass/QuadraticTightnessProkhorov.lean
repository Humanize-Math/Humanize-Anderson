import FixedMass.CompactLaw
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.Topology.Sequences

/-!
# Sequential compactness of tight finite-dimensional laws

The proof uses the Riesz representation of positive states on a compact
metric space. The state evaluations are a closed subset of a product of
compact intervals. Tightness permits a return from a compactification.
-/

open BoundedContinuousFunction CompactlySupportedContinuousMap Filter Function MeasureTheory Set
  TopologicalSpace
open scoped CompactlySupported ENNReal Topology

namespace FixedMass

noncomputable section

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

private def compactTest (f : C_c(X, ℝ)) : X →ᵇ ℝ :=
  mkOfCompact f.toContinuousMap

private def constantCompactTest (X : Type*) [TopologicalSpace X] [CompactSpace X] :
    C_c(X, ℝ) := ContinuousMap.liftCompactlySupported (1 : C(X, ℝ))

private abbrev StateValues (X : Type*) [MetricSpace X] [CompactSpace X] :=
  ∀ f : C_c(X, ℝ), Icc (-‖compactTest f‖) ‖compactTest f‖

private def probabilityStateSet (X : Type*) [MetricSpace X] [CompactSpace X] : Set (StateValues X) :=
  {v | (∀ f g, (v (f + g) : ℝ) = v f + v g) ∧
      (∀ (a : ℝ) f, (v (a • f) : ℝ) = a * v f) ∧
      (∀ f, 0 ≤ f → 0 ≤ (v f : ℝ)) ∧ v (constantCompactTest X) = (1 : ℝ)}

omit [MeasurableSpace X] [BorelSpace X] in
private theorem continuous_state_eval (f : C_c(X, ℝ)) :
    Continuous (fun v : StateValues X ↦ (v f : ℝ)) :=
  continuous_subtype_val.comp (continuous_apply f)

omit [MeasurableSpace X] [BorelSpace X] in
private theorem isClosed_probabilityStateSet : IsClosed (probabilityStateSet X) := by
  have hAdd : IsClosed {v : StateValues X | ∀ f g, (v (f + g) : ℝ) = v f + v g} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun f ↦ isClosed_iInter fun g ↦ isClosed_eq
      (continuous_state_eval _) ((continuous_state_eval f).add (continuous_state_eval g))
  have hSmul : IsClosed {v : StateValues X | ∀ (a : ℝ) f, (v (a • f) : ℝ) = a * v f} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun a ↦ isClosed_iInter fun f ↦ isClosed_eq
      (continuous_state_eval _) (continuous_const.mul (continuous_state_eval f))
  have hPos : IsClosed {v : StateValues X | ∀ f, 0 ≤ f → 0 ≤ (v f : ℝ)} := by
    simp only [show {v : StateValues X | ∀ f, 0 ≤ f → 0 ≤ (v f : ℝ)} =
      ⋂ (f : C_c(X, ℝ)) (_ : 0 ≤ f), {v | 0 ≤ (v f : ℝ)} from by
        ext v
        simp]
    exact isClosed_iInter fun f ↦ isClosed_iInter fun _ ↦
      isClosed_le continuous_const (continuous_state_eval f)
  have hOne : IsClosed {v : StateValues X | (v (constantCompactTest X) : ℝ) = 1} :=
    isClosed_eq (continuous_state_eval _) continuous_const
  exact hAdd.inter (hSmul.inter (hPos.inter hOne))

private abbrev CompactProbabilityState (X : Type*) [MetricSpace X] [CompactSpace X] :=
  probabilityStateSet X

private instance : CompactSpace (CompactProbabilityState X) :=
  isCompact_iff_compactSpace.mp isClosed_probabilityStateSet.isCompact

private def stateFunctional (s : CompactProbabilityState X) : C_c(X, ℝ) →ₗ[ℝ] ℝ where
  toFun f := s.1 f
  map_add' := s.2.1
  map_smul' := s.2.2.1

omit [MeasurableSpace X] [BorelSpace X] in
private theorem stateFunctional_pos (s : CompactProbabilityState X) :
    ∀ f, 0 ≤ f → 0 ≤ stateFunctional s f :=
  s.2.2.2.1

private def stateProbability (s : CompactProbabilityState X) : ProbabilityMeasure X := by
  let μ := RealRMK.rieszMeasure (stateFunctional_pos s)
  have hInt : (∫ _ : X, (1 : ℝ) ∂μ) = 1 := by
    have h := RealRMK.integral_rieszMeasure (stateFunctional_pos s) (constantCompactTest X)
    exact h.trans s.2.2.2.2
  have hReal : μ.real univ = 1 := by simpa [integral_const, smul_eq_mul] using hInt
  have hNotTop : μ univ ≠ ∞ := by
    intro h
    rw [Measure.real_def, h, ENNReal.toReal_top] at hReal
    norm_num at hReal
  exact ⟨μ, ⟨(ENNReal.toReal_eq_toReal hNotTop ENNReal.one_ne_top).mp (by simpa using hReal)⟩⟩

private theorem stateProbability_integral (s : CompactProbabilityState X) (f : C_c(X, ℝ)) :
    (∫ x, f x ∂(stateProbability s : Measure X)) = s.1 f :=
  RealRMK.integral_rieszMeasure (stateFunctional_pos s) f

private theorem stateProbability_continuous :
    Continuous (stateProbability : CompactProbabilityState X → ProbabilityMeasure X) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  let g : C_c(X, ℝ) := ContinuousMap.liftCompactlySupported f.toContinuousMap
  have hg (t : CompactProbabilityState X) :
      (∫ x, f x ∂(stateProbability t : Measure X)) = t.1 g :=
    stateProbability_integral t g
  simp_rw [hg]
  exact ((continuous_state_eval g).comp continuous_subtype_val).continuousAt

private def probabilityState (μ : ProbabilityMeasure X) : CompactProbabilityState X := by
  let v (f : C_c(X, ℝ)) : Icc (-‖compactTest f‖) ‖compactTest f‖ :=
    ⟨∫ x, f x ∂(μ : Measure X),
      abs_le.mp (by simpa only [Real.norm_eq_abs] using
        (compactTest f).norm_integral_le_norm (μ : Measure X))⟩
  refine ⟨v, ?_, ?_, ?_, ?_⟩
  · intro f g
    exact integral_add ((compactTest f).integrable _) ((compactTest g).integrable _)
  · intro a f
    exact integral_const_mul a f
  · intro f hf
    exact integral_nonneg hf
  · change (∫ _ : X, (1 : ℝ) ∂(μ : Measure X)) = 1
    simp [integral_const, Measure.real_def]

private theorem stateProbability_surjective :
    Surjective (stateProbability : CompactProbabilityState X → ProbabilityMeasure X) := by
  intro μ
  refine ⟨probabilityState μ, ?_⟩
  apply (ProbabilityMeasure.toFiniteMeasure_isEmbedding X).injective
  apply FiniteMeasure.ext_of_forall_integral_eq
  intro f
  let g : C_c(X, ℝ) := ContinuousMap.liftCompactlySupported f.toContinuousMap
  exact stateProbability_integral (probabilityState μ) g

/-- Weak probability laws on a compact metric space form a compact space. -/
theorem compactSpace_probabilityMeasure_compactMetric : CompactSpace (ProbabilityMeasure X) := by
  refine ⟨?_⟩
  rw [← stateProbability_surjective.range_eq]
  exact isCompact_range stateProbability_continuous

/-- Compact containment gives a weakly convergent subsequence when the state
space embeds continuously in a compact metric space with a measurable left
inverse. The tightness bound controls the mass of the compactification limit
outside the range and of its pullback outside the original compact sets. -/
theorem probabilityMeasure_tendsto_subseq_of_compactification
    {E : Type*} [TopologicalSpace E] [T2Space E] [MeasurableSpace E] [BorelSpace E]
    {f : E → X} {g : X → E} (hf : Continuous f) (hg : Measurable g)
    (hgf : LeftInverse g f) (μ : ℕ → ProbabilityMeasure E)
    (hTight : ∀ δ > (0 : ℝ≥0∞), ∃ K : Set E, IsCompact K ∧
      ∀ n, (μ n : Measure E) Kᶜ ≤ δ) :
    ∃ (ρ : ℕ → ℕ), StrictMono ρ ∧ ∃ ν : ProbabilityMeasure E,
      Tendsto (fun n ↦ μ (ρ n)) atTop (𝓝 ν) := by
  haveI := compactSpace_probabilityMeasure_compactMetric (X := X)
  let push (m : ProbabilityMeasure E) : ProbabilityMeasure X :=
    m.map hf.measurable.aemeasurable
  obtain ⟨lim, ρ, hρ, hlim⟩ := CompactSpace.tendsto_subseq (fun n ↦ push (μ n))
  have hMass (K : Set E) (hK : IsCompact K) (δ : ℝ≥0∞)
      (hδ : ∀ n, (μ n : Measure E) Kᶜ ≤ δ) :
      (lim : Measure X) (f '' K)ᶜ ≤ δ := by
    have hOpen := (hK.image hf).isClosed.isOpen_compl
    refine (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim hOpen).trans ?_
    apply liminf_le_of_frequently_le'
    refine Eventually.frequently (Eventually.of_forall fun n ↦ ?_)
    change (push (μ (ρ n)) : Measure X) (f '' K)ᶜ ≤ δ
    rw [show (push (μ (ρ n)) : Measure X) = (μ (ρ n) : Measure E).map f from rfl,
      Measure.map_apply hf.measurable hOpen.measurableSet]
    have hsub : f ⁻¹' (f '' K)ᶜ ⊆ Kᶜ := by
      intro x hx hxK
      exact hx ⟨x, hxK, rfl⟩
    exact (measure_mono hsub).trans (hδ (ρ n))
  have hRange : (f ∘ g) =ᵐ[(lim : Measure X)] id := by
    rw [EventuallyEq, ae_iff]
    refine eq_bot_iff.mpr (le_of_forall_gt_imp_ge_of_dense fun δ hδ ↦ ?_)
    obtain ⟨K, hK, hμ⟩ := hTight δ hδ
    have hsub : {x | ¬ (f ∘ g) x = id x} ⊆ (f '' K)ᶜ := by
      intro x hx hxK
      rcases hxK with ⟨y, _, rfl⟩
      exact hx (congrArg f (hgf y))
    exact (measure_mono hsub).trans (hMass K hK δ hμ)
  let ν := lim.map hg.aemeasurable
  have hPush : push ν = lim := by
    apply Subtype.ext
    change ((lim : Measure X).map g).map f = (lim : Measure X)
    rw [Measure.map_map hf.measurable hg, Measure.map_congr hRange, Measure.map_id]
  refine ⟨ρ, hρ, ν, probabilityMeasure_tendsto_of_compact_pushforward hf hgf.injective ?_ ?_⟩
  · intro δ hδ
    obtain ⟨K, hK, hμ⟩ := hTight δ hδ
    refine ⟨K, hK, ?_, Eventually.of_forall fun n ↦ hμ (ρ n)⟩
    change ((lim : Measure X).map g) Kᶜ ≤ δ
    rw [Measure.map_apply hg hK.isClosed.measurableSet.compl]
    have hsub : g ⁻¹' Kᶜ ⊆ (f '' K)ᶜ := by
      intro x hx hxK
      rcases hxK with ⟨y, hyK, rfl⟩
      exact hx (show g (f y) ∈ K by rwa [hgf y])
    exact (measure_mono hsub).trans (hMass K hK δ hμ)
  · change Tendsto (fun n ↦ push (μ (ρ n))) atTop (𝓝 (push ν))
    rw [hPush]
    exact hlim

private abbrev AngleInterval := Icc (-(Real.pi / 2)) (Real.pi / 2)

private instance : CompactSpace AngleInterval :=
  isCompact_iff_compactSpace.mp isCompact_Icc

/-- Every sequence of compactly contained Euclidean laws admits a weakly
convergent subsequence. -/
theorem euclideanProbabilityMeasure_tendsto_subseq {d : ℕ}
    (μ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    (hTight : ∀ δ > (0 : ℝ≥0∞), ∃ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K ∧
      ∀ n, (μ n : Measure (EuclideanSpace ℝ (Fin d))) Kᶜ ≤ δ) :
    ∃ (ρ : ℕ → ℕ), StrictMono ρ ∧ ∃ ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)),
      Tendsto (fun n ↦ μ (ρ n)) atTop (𝓝 ν) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)
  let f (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) : AngleInterval :=
    ⟨Real.arctan (e x j), (Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
  let g (x : Fin d → AngleInterval) := e.symm (fun j ↦ Real.tan (x j))
  have hf : Continuous f := continuous_pi fun j ↦
    (Real.continuous_arctan.comp ((continuous_apply j).comp e.continuous)).subtype_mk _
  have hg : Measurable g := e.symm.continuous.measurable.comp <| measurable_pi_lambda _ fun j ↦ by
    have heval : Measurable (fun x : Fin d → AngleInterval ↦ (x j : ℝ)) :=
      measurable_subtype_coe.comp (measurable_pi_apply j)
    simpa only [Real.tan_eq_sin_div_cos, Function.comp_apply] using
      (Real.continuous_sin.measurable.comp heval).div (Real.continuous_cos.measurable.comp heval)
  refine probabilityMeasure_tendsto_subseq_of_compactification hf hg ?_ μ hTight
  intro x
  have h : (fun j ↦ Real.tan (f x j : ℝ)) = e x := funext fun j ↦ Real.tan_arctan _
  change e.symm (fun j ↦ Real.tan (f x j : ℝ)) = x
  rw [h, e.symm_apply_apply]

omit [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- For a sequence of probabilities on a complete separable metric space,
enlarging a compact set captures the finitely many early laws at the same
tail threshold. -/
theorem probabilityMeasure_uniform_compact_of_eventually
    {E : Type*} [MetricSpace E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : ℕ → ProbabilityMeasure E) {δ : ℝ≥0∞} (hδ : 0 < δ)
    {K : Set E} (hK : IsCompact K) (hTail : ∀ᶠ n in atTop, (μ n : Measure E) Kᶜ ≤ δ) :
    ∃ L : Set E, K ⊆ L ∧ IsCompact L ∧ ∀ n, (μ n : Measure E) Lᶜ ≤ δ := by
  have hOne (n : ℕ) : ∃ L : Set E, IsCompact L ∧ (μ n : Measure E) Lᶜ ≤ δ := by
    obtain ⟨L, hL, hLtail⟩ :=
      IsTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
        (isTightMeasureSet_singleton (μ := (μ n : Measure E))) δ hδ
    exact ⟨L, hL, hLtail _ (mem_singleton _)⟩
  choose L hL hLtail using hOne
  obtain ⟨N, hN⟩ := eventually_atTop.mp hTail
  let U := K ∪ ⋃ n ∈ Finset.range N, L n
  refine ⟨U, subset_union_left, hK.union ((Finset.range N).isCompact_biUnion <|
    fun n _ ↦ hL n), fun n ↦ ?_⟩
  by_cases hn : N ≤ n
  · exact (measure_mono (compl_subset_compl.mpr subset_union_left)).trans (hN n hn)
  · have hsub : L n ⊆ U := (subset_iUnion₂ (s := fun n (_ : n ∈ Finset.range N) ↦ L n)
      n (Finset.mem_range.mpr (Nat.lt_of_not_ge hn))).trans subset_union_right
    exact (measure_mono (compl_subset_compl.mpr hsub)).trans (hLtail n)

end
end FixedMass
