import FixedMass.QuadraticTightnessProkhorov
import PAM4D.Tightness
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
Completeness of the probability metric. First transfer compact
containment at one late index to a small neighborhood uniformly on
the tail. Intersections of closed neighborhoods at decreasing radii
give tightness. For subsequential compactness, use the fixed-mass
compactification theorem on the countable cube of distance probes.
-/

noncomputable section
namespace Critical
open MeasureTheory Metric Filter Topology TopologicalSpace Set PAM4D
open scoped ENNReal
set_option maxHeartbeats 800000

variable {E : Type*} [MetricSpace E] [CompleteSpace E] [SeparableSpace E]
    [MeasurableSpace E] [BorelSpace E]

omit [CompleteSpace E] [SeparableSpace E] in
private theorem lp_compact_neighborhood {μ ν : ProbabilityMeasure E}
    {δ r : ℝ} (hd : 0 < δ) (hdr : δ ≤ r)
    (h : levyProkhorovDist (μ : Measure E) (ν : Measure E) < δ) (K : Set E) :
    (μ : Measure E) (cthickening r K)ᶜ ≤ (ν : Measure E) Kᶜ + ENNReal.ofReal δ := by
  have he := left_measure_le_of_levyProkhorovEDist_lt
    ((ENNReal.lt_ofReal_iff_toReal_lt (levyProkhorovEDist_ne_top _ _)).mpr h)
    (B := (cthickening r K)ᶜ) isClosed_cthickening.measurableSet.compl
  rw [ENNReal.toReal_ofReal hd.le] at he
  refine he.trans (add_le_add (measure_mono ?_) le_rfl)
  intro x hx hxK
  obtain ⟨y,hy,hxy⟩ := mem_thickening_iff.mp hx
  exact hy (mem_cthickening_of_dist_le y x r K hxK
    (by rw [dist_comm]; exact hxy.le.trans hdr))

/-- Uniform tightness follows from Cauchyness for the actual
Lévy–Prokhorov metric on the sequence, including its finite prefixes. -/
theorem lp_cauchy_tight {μ : ℕ → ProbabilityMeasure E}
    (h : CauchySeq (homeomorph_probabilityMeasure_levyProkhorov ∘ μ)) :
    IsTightMeasureSet (Set.range fun n => (μ n : Measure E)) := by
  apply IsTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε hε
  let r (j : ℕ) : ℝ := ((1 : ℝ) / 2) ^ j
  let a := compactErrorBudget ε
  have hr : Tendsto r atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have ha (j : ℕ) : 0 < a j := compactErrorBudget_pos hε j
  have hone (n : ℕ) : IsTightMeasureSet {(μ n : Measure E)} := isTightMeasureSet_singleton
  have boxes (j : ℕ) : ∃ K : Set E, IsCompact K ∧
      ∀ᶠ n in atTop, (μ n : Measure E) (cthickening (r j) K)ᶜ ≤ a j := by
    have hrj : 0 < r j := by unfold r; positivity
    have hb : 0 < a j / 2 := ENNReal.half_pos (ha j).ne'
    obtain ⟨δ,_,hd,hle⟩ := ENNReal.lt_iff_exists_real_btwn.mp
      (lt_min hb (ENNReal.ofReal_pos.mpr hrj))
    have hd' := ENNReal.ofReal_pos.mp hd
    have hdr : δ ≤ r j := by
      have hh := ENNReal.toReal_lt_of_lt_ofReal (lt_min_iff.mp hle).2
      rw [ENNReal.toReal_ofReal hd'.le] at hh
      exact hh.le
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp h δ hd'
    obtain ⟨K,hK,hμ⟩ := IsTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
      (hone N) _ hb
    refine ⟨K,hK,?_⟩
    filter_upwards [eventually_ge_atTop N] with n hn
    have hdist : levyProkhorovDist (μ n : Measure E) (μ N : Measure E) < δ :=
      hN n hn N le_rfl
    exact (lp_compact_neighborhood hd' hdr hdist K).trans
      ((add_le_add (hμ _ (mem_singleton _)) (lt_min_iff.mp hle).1.le).trans_eq
        (ENNReal.add_halves _))
  choose K hK hμ using boxes
  obtain ⟨C,hC,hall⟩ := compactContainment_from_eventual_closed_approximants
    (fun n => (μ n : Measure E)) hone hK hr ha hμ
  refine ⟨C,hC,?_⟩
  rintro _ ⟨n,rfl⟩
  exact (hall n).trans_eq (tsum_compactErrorBudget ε)

/-- A tight sequence of probability laws on E has a weakly
convergent subsequence. Continuous distance probes separate points,
and the measurable embedding gives a measurable inverse on its image. -/
theorem tight_law_subsequence (μ : ℕ → ProbabilityMeasure E)
    (h : IsTightMeasureSet (Set.range fun n => (μ n : Measure E))) :
    ∃ (ρ : ℕ → ℕ), StrictMono ρ ∧ ∃ ν : ProbabilityMeasure E,
      Tendsto (fun n => μ (ρ n)) atTop (𝓝 ν) := by
  haveI : Nonempty E := (μ 0).nonempty
  letI : MetricSpace (ℕ → Set.Icc (0 : ℝ) 1) := metrizableSpaceMetric _
  let f (x : E) (n : ℕ) : Set.Icc (0 : ℝ) 1 :=
    ⟨Real.exp (-dist x (denseSeq E n)), (Real.exp_pos _).le,
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr dist_nonneg)⟩
  have hf : Continuous f := continuous_pi fun n =>
    (continuous_id.dist continuous_const).neg.rexp.subtype_mk _
  have hinj : Function.Injective f := by
    intro x y he
    have heq : (fun z => dist x z) ∘ denseSeq E = (fun z => dist y z) ∘ denseSeq E := by
      funext n
      have hv : Real.exp (-dist x (denseSeq E n)) = Real.exp (-dist y (denseSeq E n)) :=
        congrArg Subtype.val (congrFun he n)
      exact neg_injective (Real.exp_injective hv)
    have hd := (denseRange_denseSeq E).equalizer (continuous_const.dist continuous_id)
      (continuous_const.dist continuous_id) heq
    exact dist_eq_zero.mp ((congrFun hd y).trans (dist_self _))
  have hm := hf.measurableEmbedding hinj
  obtain ⟨g,hg,hgf⟩ := hm.exists_measurable_extend (measurable_id (α := E)) (fun _ => inferInstance)
  refine FixedMass.probabilityMeasure_tendsto_subseq_of_compactification hf hg
    (fun x => congrFun hgf x) μ ?_
  intro ε hε
  obtain ⟨K,hK,hall⟩ := IsTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp h ε hε
  exact ⟨K,hK,fun n => hall _ (Set.mem_range_self n)⟩

/-- Completeness of the unscaled Lévy–Prokhorov metric. -/
theorem levyProkhorov_complete (E : Type*) [MetricSpace E] [CompleteSpace E]
    [SeparableSpace E] [MeasurableSpace E] [BorelSpace E] :
    CompleteSpace (LevyProkhorov (ProbabilityMeasure E)) := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  let e := homeomorph_probabilityMeasure_levyProkhorov (Ω := E)
  let μ := e.symm ∘ u
  have he : e ∘ μ = u := funext fun _ => e.apply_symm_apply _
  have hc : CauchySeq (e ∘ μ) := he.symm ▸ hu
  obtain ⟨ρ,hρ,ν,hν⟩ := tight_law_subsequence μ (lp_cauchy_tight hc)
  refine ⟨e ν,tendsto_nhds_of_cauchySeq_of_subseq hu hρ.tendsto_atTop ?_⟩
  exact ((e.continuous.tendsto ν).comp hν).congr'
    (.of_forall fun n => congrFun he (ρ n))

end Critical
