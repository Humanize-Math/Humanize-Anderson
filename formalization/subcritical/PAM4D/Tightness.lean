import PAM4D.Main
import Mathlib.MeasureTheory.Measure.Tight

/-!
# Tightness from compact approximants

A closed neighborhood of a compact set need not be compact in an
infinite-dimensional Sobolev space. Closed neighborhoods at radii
tending to zero jointly give a closed, totally bounded set.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace PAM4D

section Metric

variable {E : Type*} [MetricSpace E] [CompleteSpace E]

/-- Shrinking neighborhoods of compact sets have a compact intersection
in a complete metric space. Neither nesting nor a compact neighborhood
of an individual approximant is required. -/
theorem isCompact_inter_closed_approximants {K : ℕ → Set E} {r : ℕ → ℝ}
    (hK : ∀ j, IsCompact (K j)) (hr : Tendsto r atTop (𝓝 0)) :
    IsCompact (⋂ j, cthickening (r j) (K j)) := by
  refine isCompact_of_totallyBounded_isClosed ?_ (isClosed_iInter (fun _ ↦ isClosed_cthickening))
  apply Metric.totallyBounded_iff.mpr
  intro ε hε
  obtain ⟨j, hj⟩ := (hr.eventually (Iio_mem_nhds (half_pos hε))).exists
  obtain ⟨U, hU, hcover⟩ :=
    Metric.totallyBounded_iff.mp (hK j).totallyBounded (ε / 2) (half_pos hε)
  refine ⟨U, hU, fun x hx ↦ ?_⟩
  have hxj : x ∈ cthickening (r j) (K j) := mem_iInter.mp hx j
  have hxy := (cthickening_subset_thickening' (half_pos hε) hj (K j)) hxj
  obtain ⟨y, hy, hxy⟩ := Metric.mem_thickening_iff.mp hxy
  obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.mp (hcover hy)
  exact mem_iUnion₂.mpr ⟨z, hz, mem_ball.mpr
    ((dist_triangle x y z).trans_lt (by linarith [mem_ball.mp hyz]))⟩

variable [MeasurableSpace E]

omit [CompleteSpace E] in
/-- Countable union bound on the complement of the compact intersection. -/
theorem measure_compl_inter_closed_approximants {μ : Measure E}
    {K : ℕ → Set E} {r : ℕ → ℝ} {a : ℕ → ℝ≥0∞}
    (hμ : ∀ j, μ (cthickening (r j) (K j))ᶜ ≤ a j) :
    μ (⋂ j, cthickening (r j) (K j))ᶜ ≤ ∑' j, a j := by
  rw [compl_iInter]
  exact (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum hμ)

/-- A set of laws with uniformly summable compact-approximation errors has
uniform compact containment at the sum of the error budgets. -/
theorem compactContainment_from_closed_approximants {ι : Type*} (laws : ι → Measure E)
    {K : ℕ → Set E} {r : ℕ → ℝ} {a : ℕ → ℝ≥0∞}
    (hK : ∀ j, IsCompact (K j)) (hr : Tendsto r atTop (𝓝 0))
    (hμ : ∀ i j, laws i (cthickening (r j) (K j))ᶜ ≤ a j) :
    ∃ C : Set E, IsCompact C ∧ ∀ i, laws i Cᶜ ≤ ∑' j, a j :=
  ⟨_, isCompact_inter_closed_approximants hK hr,
    fun i ↦ measure_compl_inter_closed_approximants (hμ i)⟩

end Metric

section Coupled

variable {E Ω ι : Type*} [MetricSpace E] [CompleteSpace E] [MeasurableSpace E]
  [OpensMeasurableSpace E] [MeasurableSpace Ω]

omit [CompleteSpace E] in
/-- The two ways to miss a closed neighborhood: the approximating field is
outside its compact set, or the two fields are too far apart. -/
theorem measure_compl_cthickening_of_coupling {μ : Measure Ω}
    {X Y : Ω → E} {K : Set E} {r : ℝ} {a b : ℝ≥0∞}
    (hX : Measurable X)
    (hY : μ (Y ⁻¹' Kᶜ) ≤ a)
    (hclose : μ {ω | r < dist (X ω) (Y ω)} ≤ b) :
    μ.map X (cthickening r K)ᶜ ≤ a + b := by
  rw [Measure.map_apply hX isClosed_cthickening.measurableSet.compl]
  have hsubset : X ⁻¹' (cthickening r K)ᶜ ⊆ Y ⁻¹' Kᶜ ∪ {ω | r < dist (X ω) (Y ω)} := by
    intro ω hω
    by_cases hmem : Y ω ∈ K
    · right
      by_contra hfar
      exact hω (mem_cthickening_of_dist_le (X ω) (Y ω) r K hmem (le_of_not_gt hfar))
    · exact Or.inl hmem
  exact (measure_mono hsubset).trans ((measure_union_le _ _).trans (add_le_add hY hclose))

/-- Compact containment for the laws of a field from compactly contained
approximants and a summable family of comparison errors. -/
theorem compactContainment_from_coupled_approximants (μ : ι → Measure Ω)
    {X : ι → Ω → E} {Y : ℕ → ι → Ω → E} {K : ℕ → Set E}
    {r : ℕ → ℝ} {a b : ℕ → ℝ≥0∞}
    (hX : ∀ i, Measurable (X i)) (hK : ∀ j, IsCompact (K j))
    (hr : Tendsto r atTop (𝓝 0))
    (hY : ∀ i j, μ i (Y j i ⁻¹' (K j)ᶜ) ≤ a j)
    (hclose : ∀ i j, μ i {ω | r j < dist (X i ω) (Y j i ω)} ≤ b j) :
    ∃ C : Set E, IsCompact C ∧ ∀ i, (μ i).map (X i) Cᶜ ≤ ∑' j, (a j + b j) :=
  compactContainment_from_closed_approximants (fun i ↦ (μ i).map (X i)) hK hr
    (fun i j ↦ measure_compl_cthickening_of_coupling (hX i) (hY i j) (hclose i j))

/-- Tightness of a family of pushforward measures from a family of
compact approximants available at every positive error budget. -/
theorem isTightMeasureSet_of_coupled_approximants (μ : ι → Measure Ω) {X : ι → Ω → E}
    (hX : ∀ i, Measurable (X i))
    (happrox : ∀ ε > (0 : ℝ≥0∞),
      ∃ (Y : ℕ → ι → Ω → E) (K : ℕ → Set E) (r : ℕ → ℝ) (a b : ℕ → ℝ≥0∞),
        (∀ j, IsCompact (K j)) ∧ Tendsto r atTop (𝓝 0) ∧
        (∀ i j, μ i (Y j i ⁻¹' (K j)ᶜ) ≤ a j) ∧
        (∀ i j, μ i {ω | r j < dist (X i ω) (Y j i ω)} ≤ b j) ∧ (∑' j, (a j + b j)) ≤ ε) :
    IsTightMeasureSet (range fun i ↦ (μ i).map (X i)) := by
  refine IsTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr fun ε hε ↦ ?_
  obtain ⟨Y, K, r, a, b, hK, hr, hY, hclose, herr⟩ := happrox ε hε
  obtain ⟨C, hC, hCμ⟩ := compactContainment_from_coupled_approximants μ hX hK hr hY hclose
  refine ⟨C, hC, ?_⟩
  rintro _ ⟨i, rfl⟩
  exact (hCμ i).trans herr

end Coupled

section SequentialLaws

variable {E : Type*} [MetricSpace E] [CompleteSpace E] [MeasurableSpace E]

/-- The summable dyadic error budget used for countably many cutoffs. -/
noncomputable def compactErrorBudget (ε : ℝ≥0∞) (j : ℕ) : ℝ≥0∞ :=
  ε * ENNReal.ofReal (((1 : ℝ) / 2) ^ (j + 1))

theorem compactErrorBudget_pos {ε : ℝ≥0∞} (hε : 0 < ε) (j : ℕ) :
    0 < compactErrorBudget ε j := by
  unfold compactErrorBudget
  exact ENNReal.mul_pos hε.ne' (ENNReal.ofReal_pos.mpr (by positivity)).ne'

theorem tsum_compactErrorBudget (ε : ℝ≥0∞) :
    (∑' j, compactErrorBudget ε j) = ε := by
  have hsum : Summable (fun j : ℕ ↦ ((1 : ℝ) / 2) ^ (j + 1)) := by
    simp only [pow_succ']
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hone : (∑' j : ℕ, ((1 : ℝ) / 2) ^ (j + 1)) = 1 := by
    simp only [pow_succ']
    rw [tsum_mul_left, tsum_geometric_two]
    norm_num
  unfold compactErrorBudget
  rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum,
    hone, ENNReal.ofReal_one, mul_one]

private theorem compactErrorBudget_double_tail (ε : ℝ≥0∞) (j : ℕ) :
    compactErrorBudget ε (j + 1) + compactErrorBudget ε (j + 1) = compactErrorBudget ε j := by
  unfold compactErrorBudget
  rw [← mul_add, ← ENNReal.ofReal_add (by positivity) (by positivity), pow_succ]
  congr 2
  ring

/-- Each approximation may hold only eventually along the sequence. Enlarge
its compact set by finitely many compact sets to cover the early laws. -/
theorem compactContainment_from_eventual_closed_approximants (laws : ℕ → Measure E)
    {K : ℕ → Set E} {r : ℕ → ℝ} {a : ℕ → ℝ≥0∞}
    (hSingle : ∀ i, IsTightMeasureSet {laws i})
    (hK : ∀ j, IsCompact (K j)) (hr : Tendsto r atTop (𝓝 0))
    (ha : ∀ j, 0 < a j)
    (hμ : ∀ j, ∀ᶠ i in atTop, laws i (cthickening (r j) (K j))ᶜ ≤ a j) :
    ∃ C : Set E, IsCompact C ∧ ∀ i, laws i Cᶜ ≤ ∑' j, a j := by
  have hpadding (j : ℕ) : ∃ K' : Set E, IsCompact K' ∧
      ∀ i, laws i (cthickening (r j) K')ᶜ ≤ a j := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hμ j)
    have hprefix (i : ℕ) : ∃ G : Set E, IsCompact G ∧ laws i Gᶜ ≤ a j := by
      obtain ⟨G, hG, hGi⟩ := IsTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
        (hSingle i) _ (ha j)
      exact ⟨G, hG, hGi _ (by simp)⟩
    choose G hG hGi using hprefix
    let K' := K j ∪ ⋃ i ∈ Finset.range N, G i
    have hK' : IsCompact K' :=
      (hK j).union ((Finset.range N).isCompact_biUnion (fun i _ ↦ hG i))
    refine ⟨K', hK', fun i ↦ ?_⟩
    by_cases hi : N ≤ i
    · have hsub : K j ⊆ K' := subset_union_left
      exact (measure_mono (compl_subset_compl.mpr (cthickening_subset_of_subset _ hsub))).trans
        (hN i hi)
    · have hsub : G i ⊆ K' := by
        intro x hx
        exact Or.inr (mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr (lt_of_not_ge hi), hx⟩)
      exact (measure_mono (compl_subset_compl.mpr (hsub.trans (self_subset_cthickening _)))).trans
        (hGi i)
  choose K' hK' hμ' using hpadding
  exact compactContainment_from_closed_approximants laws hK' hr (fun i j ↦ hμ' j i)

variable [BorelSpace E] [SecondCountableTopology E]

/-- Weak convergence gives uniform tightness along the full sequence,
including its finite prefixes. The proof uses the same compact
intersection as the approximation argument. -/
theorem isTightMeasureSet_of_weak_convergence {μ : ProbabilityMeasure E}
    {μs : ℕ → ProbabilityMeasure E} (h : Tendsto μs atTop (𝓝 μ)) :
    IsTightMeasureSet (range fun i ↦ (μs i : Measure E)) := by
  refine IsTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr fun ε hε ↦ ?_
  let r (j : ℕ) : ℝ := ((1 : ℝ) / 2) ^ j
  let a := compactErrorBudget ε
  have hr : Tendsto r atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have ha (j : ℕ) : 0 < a j := compactErrorBudget_pos hε j
  have hSingle (i : ℕ) : IsTightMeasureSet {((μs i : Measure E))} := isTightMeasureSet_singleton
  have hL : IsTightMeasureSet {(μ : Measure E)} := isTightMeasureSet_singleton
  have hK (j : ℕ) : ∃ K : Set E, IsCompact K ∧
      ∀ᶠ i in atTop, (μs i : Measure E) (cthickening (r j) K)ᶜ ≤ a j := by
    obtain ⟨δ, hδ, hδa⟩ := exists_between (ha j)
    obtain ⟨K, hK, hKμ⟩ := IsTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hL δ hδ
    have hrj : 0 < r j := by dsimp [r]; positivity
    let G := thickening (r j) K
    have hG : IsOpen G := isOpen_thickening
    have hsub : K ⊆ G := self_subset_thickening hrj K
    have hlim :
        atTop.limsup (fun i ↦ (μs i : Measure E) Gᶜ) < a j :=
      (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h hG.isClosed_compl).trans_lt <|
      ((measure_mono (compl_subset_compl.mpr hsub)).trans (hKμ _ (by simp))).trans_lt hδa
    refine ⟨K, hK, (eventually_lt_of_limsup_lt hlim).mono (fun i hi ↦ ?_)⟩
    exact (measure_mono (compl_subset_compl.mpr (thickening_subset_cthickening _ _))).trans hi.le
  choose K hcomp hnear using hK
  obtain ⟨C, hC, hCμ⟩ :=
    compactContainment_from_eventual_closed_approximants (fun i ↦ (μs i : Measure E))
      hSingle hcomp hr ha hnear
  refine ⟨C, hC, ?_⟩
  rintro _ ⟨i, rfl⟩
  exact (hCμ i).trans_eq (tsum_compactErrorBudget ε)

/-- In the setting of `ConvergesInLaw`, the compact containment bound
applies to the pushforward laws of the original random variables. -/
theorem ConvergesInLaw.isTightMeasureSet {Ω : Type*} [MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {X : ℕ → Ω → E} {Y : Ω → E}
    {hX : ∀ i, Measurable (X i)} {hY : Measurable Y}
    (h : ConvergesInLaw P atTop hX hY) :
    IsTightMeasureSet (range fun i ↦ (P.map (hX i).aemeasurable : Measure E)) :=
  isTightMeasureSet_of_weak_convergence h

end SequentialLaws

section UniformApproximation

variable {Ω ι E : Type*} [MeasurableSpace Ω] [MetricSpace E] [CompleteSpace E]
  [MeasurableSpace E] [OpensMeasurableSpace E]

/-- Uniform approximation in probability by tight families implies tightness.
The approximating indices may depend on the target neighborhood radius
and on its probability budget. -/
theorem isTightMeasureSet_of_uniform_coupled_approximation (μ : ι → Measure Ω)
    {X : ι → Ω → E} {Y : ℕ → ι → Ω → E}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ k i, Measurable (Y k i))
    (hTight : ∀ k, IsTightMeasureSet (range fun i ↦ (μ i).map (Y k i)))
    (hclose : ∀ r > (0 : ℝ), ∀ δ > (0 : ℝ≥0∞), ∃ k : ℕ,
      ∀ i, μ i {ω | r < dist (X i ω) (Y k i ω)} ≤ δ) :
    IsTightMeasureSet (range fun i ↦ (μ i).map (X i)) := by
  apply isTightMeasureSet_of_coupled_approximants μ hX
  intro ε hε
  let r (j : ℕ) : ℝ := ((1 : ℝ) / 2) ^ j
  let b (j : ℕ) := compactErrorBudget ε (j + 1)
  have hr : Tendsto r atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hr₀ (j : ℕ) : 0 < r j := by dsimp [r]; positivity
  have hb (j : ℕ) : 0 < b j := compactErrorBudget_pos hε _
  have hchoose (j : ℕ) := hclose (r j) (hr₀ j) (b j) (hb j)
  choose k hnear using hchoose
  have hcomp (j : ℕ) : ∃ K : Set E, IsCompact K ∧
      ∀ i, μ i (Y (k j) i ⁻¹' Kᶜ) ≤ b j := by
    obtain ⟨K, hK, hKμ⟩ :=
      IsTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp (hTight (k j)) _ (hb j)
    refine ⟨K, hK, fun i ↦ ?_⟩
    rw [← Measure.map_apply (hY (k j) i) hK.isClosed.measurableSet.compl]
    exact hKμ _ (mem_range_self i)
  choose K hK hbad using hcomp
  refine ⟨fun j ↦ Y (k j), K, r, b, b, hK, hr, fun i j ↦ hbad j i,
    fun i j ↦ hnear j i, ?_⟩
  simp_rw [b, compactErrorBudget_double_tail]
  rw [tsum_compactErrorBudget]

end UniformApproximation

end PAM4D
