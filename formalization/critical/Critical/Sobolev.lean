import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith

/-!
Section 15. Finite projections and the passage to a stronger topology.
The Cauchy proof works directly on laws, allowing arbitrary terminal filters.
-/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace Critical

section Upgrade

variable {X Y ι : Type*} [TopologicalSpace X] [T2Space X]
    [MetricSpace Y] [CompleteSpace Y] {l : Filter ι} [l.NeBot]

/-- If the finite projections converge in the stronger space and tails are
uniformly negligible, the strong laws converge to a lift of the weak law. -/
theorem sobolev_upgrade (weaker : Y → X) (hweak : Continuous weaker)
    (truncate : ℕ → X → Y) (htr : ∀ n, Continuous (truncate n))
    {p : ι → Y} {x : X} (hp : Tendsto (weaker ∘ p) l (𝓝 x))
    (htail : ∀ δ : ℝ, 0 < δ → ∃ n : ℕ, ∀ᶠ i in l,
      dist (p i) (truncate n (weaker (p i))) ≤ δ) :
    ∃ y : Y, weaker y = x ∧ Tendsto p l (𝓝 y) := by
  have hc : Cauchy (l.map p) := by
    refine Metric.cauchy_iff.mpr ⟨inferInstance, ?_⟩
    intro ε hε
    obtain ⟨n, hn⟩ := htail (ε/4) (by linarith)
    have hlim := ((htr n).tendsto x).comp hp
    have hh := Metric.tendsto_nhds.mp hlim (ε/4) (by linarith)
    refine ⟨Metric.ball (truncate n x) (ε/2), ?_, ?_⟩
    · change ∀ᶠ i in l, dist (p i) (truncate n x) < ε/2
      filter_upwards [hn, hh] with i hi hi'
      exact (dist_triangle _ (truncate n (weaker (p i))) _).trans_lt
        ((add_lt_add_of_le_of_lt hi hi').trans_eq (by ring))
    · intro a ha b hb
      rw [Metric.mem_ball] at ha hb
      exact (dist_triangle_right a b (truncate n x)).trans_lt (by linarith)
  obtain ⟨y, hy⟩ := cauchy_iff_exists_le_nhds.mp hc
  have ht : Tendsto p l (𝓝 y) := hy
  exact ⟨y, tendsto_nhds_unique ((hweak.tendsto y).comp ht) hp, ht⟩

/-- Injectivity identifies every lift with any previously constructed one. -/
theorem sobolev_upgrade_to (weaker : Y → X) (hweak : Continuous weaker)
    (truncate : ℕ → X → Y) (htr : ∀ n, Continuous (truncate n))
    {p : ι → Y} {x : X} (hp : Tendsto (weaker ∘ p) l (𝓝 x))
    (htail : ∀ δ : ℝ, 0 < δ → ∃ n : ℕ, ∀ᶠ i in l,
      dist (p i) (truncate n (weaker (p i))) ≤ δ)
    (hinj : Function.Injective weaker) {y : Y} (hy : weaker y = x) :
    Tendsto p l (𝓝 y) := by
  obtain ⟨z, hz, ht⟩ := sobolev_upgrade weaker hweak truncate htr hp htail
  rwa [← hinj (hz.trans hy.symm)]

end Upgrade


section Projection

variable {Ω Z : Type*} [MeasurableSpace Ω] [MetricSpace Z]
    [MeasurableSpace Z] [OpensMeasurableSpace Z] {μ : Measure Ω} [IsFiniteMeasure μ]

omit [IsFiniteMeasure μ] in
private theorem map_thickening_bound {f g : Ω → Z} (hf : Measurable f) (hg : Measurable g)
    {δ : ℝ} {B : Set Z} (hB : MeasurableSet B) :
    μ.map f B ≤ μ.map g (Metric.thickening δ B) + μ {ω | δ ≤ dist (f ω) (g ω)} := by
  rw [Measure.map_apply hf hB, Measure.map_apply hg Metric.isOpen_thickening.measurableSet]
  refine (measure_mono ?_).trans (measure_union_le _ _)
  intro ω hω
  rcases le_or_gt δ (dist (f ω) (g ω)) with h | h
  · exact Or.inr h
  · exact Or.inl (Metric.mem_thickening_iff.mpr ⟨f ω, hω, (dist_comm _ _).trans_lt h⟩)

/-- From a coupled tail probability to a quantitative distance between laws. -/
theorem projection_law_bound {f g : Ω → Z} (hf : Measurable f) (hg : Measurable g)
    {δ : ℝ} (hδ : 0 ≤ δ) (hp : μ.real {ω | δ ≤ dist (f ω) (g ω)} ≤ δ) :
    levyProkhorovDist (μ.map f) (μ.map g) ≤ δ := by
  have he : μ {ω | δ ≤ dist (f ω) (g ω)} ≤ ENNReal.ofReal δ := by
    simpa [Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ _)] using ENNReal.ofReal_le_ofReal hp
  have hh : levyProkhorovEDist (μ.map f) (μ.map g) ≤ ENNReal.ofReal δ := by
    apply sInf_le
    intro B hB
    rw [ENNReal.toReal_ofReal hδ]
    refine ⟨(map_thickening_bound hf hg hB).trans (add_le_add le_rfl he), ?_⟩
    refine (map_thickening_bound hg hf hB).trans (add_le_add le_rfl ?_)
    simpa only [dist_comm] using he
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hh).trans_eq (ENNReal.toReal_ofReal hδ)

private theorem band_union_bound (μ : Measure Ω) [IsFiniteMeasure μ] (s : Finset ℕ)
    (E : ℕ → Set Ω) : μ.real (⋃ i ∈ s, E i) ≤ ∑ i ∈ s, μ.real (E i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.set_biUnion_insert]
    exact (measureReal_union_le _ _).trans (add_le_add le_rfl ih)

/-- Compare the terminal law with a finite projection. The endpoint and
intermediate bands are allowed separate exceptional sets. -/
theorem band_law_bound {f g : Ω → Z} (hf : Measurable f) (hg : Measurable g)
    (s : Finset ℕ) (E : ℕ → Set Ω) (D : Set Ω)
    (energy prob : ℕ → ℝ) (terminalEnergy terminalProb : ℝ)
    (he : ∀ i ∈ s, μ.real (E i) ≤ prob i) (hd : μ.real D ≤ terminalProb)
    (hgood : ∀ ω ∉ D, (∀ i ∈ s, ω ∉ E i) →
      dist (f ω) (g ω) ^ 2 ≤ terminalEnergy + ∑ i ∈ s, energy i)
    {δ : ℝ} (hδ : 0 < δ)
    (hprobs : terminalProb + ∑ i ∈ s, prob i ≤ δ)
    (henergy : terminalEnergy + ∑ i ∈ s, energy i < δ ^ 2) :
    levyProkhorovDist (μ.map f) (μ.map g) ≤ δ := by
  apply projection_law_bound hf hg hδ.le
  have hs : {ω | δ ≤ dist (f ω) (g ω)} ⊆ D ∪ ⋃ i ∈ s, E i := by
    intro ω hω
    by_contra hb
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hb
    exact (not_le_of_gt ((hgood ω hb.1 hb.2).trans_lt henergy))
      (pow_le_pow_left₀ hδ.le hω 2)
  exact (measureReal_mono hs).trans ((measureReal_union_le _ _).trans ((add_le_add hd
    ((band_union_bound μ s E).trans (Finset.sum_le_sum he))).trans hprobs))

end Projection

/-- Exponential summation over any finite set of scales beyond `J`, including
the dyadic scales between the comparison index and the endpoint. -/
theorem finite_band_sum {a : ℝ} (ha : 0 < a) {J : ℕ} (s : Finset ℕ)
    (hs : ∀ i ∈ s, J ≤ i) :
    ∑ i ∈ s, Real.exp (-a * i) ≤ Real.exp (-a * J) * (1 - Real.exp (-a))⁻¹ := by
  have he : Real.exp (-a) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have he' := (Real.exp_pos (-a)).le
  have hj : ∀ i ∈ s, ∀ j ∈ s, i - J = j - J → i = j := by
    intro x hx y hy hxy
    have hx' := hs x hx
    have hy' := hs y hy
    omega
  calc
    _ = Real.exp (-a * J) * ∑ i ∈ s.image (fun i => i-J), Real.exp (-a) ^ i := by
      rw [Finset.sum_image hj, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [← Real.exp_nat_mul, ← Real.exp_add, Nat.cast_sub (hs i hi)]
      congr 1
      ring
    _ ≤ Real.exp (-a * J) * ∑' i : ℕ, Real.exp (-a) ^ i := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      exact (summable_geometric_of_lt_one he' he).sum_le_tsum _ (fun i _ => pow_nonneg he' i)
    _ = _ := by rw [tsum_geometric_of_lt_one he' he]

/-- The factor on the squared Sobolev energy comes from the Fourier weight
times the square of the Hilbert--Schmidt bound. -/
theorem intermediate_band_sum {α ξ t : ℝ} (ha : 0 < 2*t*α - 4*ξ)
    {J : ℕ} (s : Finset ℕ) (hs : ∀ i ∈ s, J ≤ i) :
    ∑ i ∈ s, Real.exp (-2*t*α*i) * (2 * Real.exp (2*ξ*i))^2 ≤
      4 * (Real.exp (-(2*t*α - 4*ξ) * J) * (1 - Real.exp (-(2*t*α - 4*ξ)))⁻¹) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (finite_band_sum ha s hs) (by norm_num : (0 : ℝ) ≤ 4))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_pow, ← Real.exp_nat_mul, ← mul_assoc, mul_comm (Real.exp _), mul_assoc,
    ← Real.exp_add]
  exact le_of_eq (by norm_num; ring)

/-- Geometric summation with the logarithmic shell loss. -/
theorem shell_series {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (A B : ℝ) :
    Summable (fun j : ℕ => r^j * (A + B*j)) ∧
    ∑' j : ℕ, r^j * (A + B*j) =
      A * (1-r)⁻¹ + B * ∑' j : ℕ, (j : ℝ) * r^j := by
  have hs := summable_geometric_of_lt_one hr hr'
  have hs' : Summable (fun j : ℕ => (j : ℝ)*r^j) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 (r := r)
      (by simpa [Real.norm_eq_abs, abs_of_nonneg hr] using hr')
  have hf : (fun j : ℕ => r^j * (A + B*j)) =
      (fun j : ℕ => A * r^j + B * ((j : ℝ) * r^j)) := by
    ext j
    ring
  rw [hf]
  refine ⟨(hs.mul_left A).add (hs'.mul_left B), ?_⟩
  rw [(hs.mul_left A).tsum_add (hs'.mul_left B), hs.tsum_mul_left, hs'.tsum_mul_left,
    tsum_geometric_of_lt_one hr hr']

/-- The infinite shells above the terminal frequency.
Set `a = 2tα`, `b = 3ξ` and `r = 2^(-2t)`. -/
theorem terminal_shell_limit {a b r : ℝ} (ha : 0 < a) (hb : b < a)
    (hr : 0 ≤ r) (hr' : r < 1) (α : ℝ) :
    Tendsto (fun n : ℕ => ∑' j : ℕ, Real.exp (-a*n) * r^j *
      (Real.exp (b*n) + 1 + α*n + j)) atTop (𝓝 0) := by
  have hx {d : ℝ} (hd : 0 < d) : Tendsto (fun n : ℕ => Real.exp (-d*n)) atTop (𝓝 0) := by
    simp_rw [mul_comm (-d), Real.exp_nat_mul]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by linarith))
  have hy : Tendsto (fun n : ℕ => (n : ℝ) * Real.exp (-a*n)) atTop (𝓝 0) := by
    simp_rw [mul_comm (-a), Real.exp_nat_mul]
    simpa using tendsto_pow_const_mul_const_pow_of_lt_one 1 (Real.exp_pos (-a)).le
      (Real.exp_lt_one_iff.mpr (by linarith))
  have ht := (((hx (sub_pos.mpr hb)).add (hx ha)).add (hy.const_mul α)).mul_const ((1-r)⁻¹)
  have ht' := ht.add ((hx ha).mul_const (∑' j : ℕ, (j : ℝ) * r^j))
  simp only [zero_mul, mul_zero, add_zero] at ht'
  refine ht'.congr' (Filter.Eventually.of_forall fun n => ?_)
  dsimp only
  rw [← (shell_series hr hr' _ _).2]
  apply tsum_congr
  intro j
  rw [show -(a-b)*(n : ℝ) = -a*n + b*n by ring, Real.exp_add]
  ring

section Transfer

variable {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]

/-- Comparison of bounded Lipschitz tests transfers a Hilbert--Schmidt band
tail at threshold `b` to the actual law at threshold `2 b`, using a ramp of
width one. The distance cost of the comparison can be chosen as
`max 1 L * BLerror`, with `L` the norm of the finite projection. -/
theorem bandprob_of_test_comparison {μ ν : Measure Z}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {A : Z → ℝ} (hA : Continuous A)
    {b L cost : ℝ} (hb : 1 ≤ b) (hL : ∀ x y, |A x - A y| ≤ L * dist x y)
    (hcomp : ∀ f : Z → ℝ, Continuous f → (∀ z, |f z| ≤ 1) →
      (∀ x y, |f x - f y| ≤ L * dist x y) →
      (∫ x, f x ∂μ) - (∫ x, f x ∂ν) ≤ cost) :
    μ.real {x | 2*b < A x} ≤ ν.real {x | b < A x} + cost := by
  let f := fun z => min 1 (max 0 (A z - b))
  have hf : Continuous f := by unfold f; fun_prop
  have hf₀ (z) : 0 ≤ f z := le_min (by norm_num) (le_max_left _ _)
  have hf₁ (z) : f z ≤ 1 := min_le_left _ _
  have hf' (z) : |f z| ≤ 1 := (abs_of_nonneg (hf₀ z)).trans_le (hf₁ z)
  have hfl (x y) : |f x - f y| ≤ L * dist x y := by
    refine le_trans ?_ (hL x y)
    unfold f
    refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
    · simp
    · refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_) <;> simp
  have hi (ρ : Measure Z) [IsFiniteMeasure ρ] : Integrable f ρ := by
    refine (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun z => by simpa using hf' z
  have hbig : MeasurableSet {x | 2*b < A x} := measurableSet_lt measurable_const hA.measurable
  have hsmall : MeasurableSet {x | b < A x} := measurableSet_lt measurable_const hA.measurable
  have hμ : μ.real {x | 2*b < A x} ≤ ∫ x, f x ∂μ := by
    rw [← integral_indicator_one hbig]
    apply integral_mono ((integrable_const _).indicator hbig) (hi μ)
    intro z
    by_cases hz : 2*b < A z
    · rw [Set.indicator_of_mem (by exact hz)]
      exact le_min le_rfl ((show 1 ≤ A z - b by linarith).trans (le_max_right _ _))
    · rw [Set.indicator_of_not_mem (by exact hz)]
      exact hf₀ z
  have hν : (∫ x, f x ∂ν) ≤ ν.real {x | b < A x} := by
    rw [← integral_indicator_one hsmall]
    apply integral_mono (hi ν) ((integrable_const _).indicator hsmall)
    intro z
    by_cases hz : b < A z
    · rw [Set.indicator_of_mem (by exact hz)]
      exact hf₁ z
    · rw [Set.indicator_of_not_mem (by exact hz)]
      exact (min_le_right _ _).trans (max_le le_rfl (by linarith))
  linarith [hcomp f hf hf' hfl]

end Transfer

/-- Assemble the endpoint and band bounds into the uniform tail estimate
needed in `sobolev_upgrade`. No common coupling of different terminal scales
is required. Each terminal law is compared with its own projection. -/
theorem projection_tail_of_bands
    {Ω Z ι : Type*} [MeasurableSpace Ω] [MetricSpace Z]
    [MeasurableSpace Z] [OpensMeasurableSpace Z] {l : Filter ι}
    (μ : ι → Measure Ω) [∀ i, IsFiniteMeasure (μ i)]
    (f : ι → Ω → Z) (g : ℕ → ι → Ω → Z)
    (hf : ∀ i, Measurable (f i)) (hg : ∀ n i, Measurable (g n i))
    (s : ℕ → ι → Finset ℕ) (E : ι → ℕ → Set Ω) (D : ι → Set Ω)
    (u : ι → ℝ) (hu : Tendsto u l (𝓝 0))
    (hd : Tendsto (fun i => (μ i).real (D i)) l (𝓝 0))
    {a b C : ℝ} (ha : 0 < a) (hb : 0 < b) (hC : 0 ≤ C)
    (h : ∀ᶠ n in atTop, ∀ᶠ i in l,
       (∀ k ∈ s n i, n ≤ k) ∧
       (∀ k ∈ s n i, (μ i).real (E i k) ≤ C * Real.exp (-a*k)) ∧
       (∀ ω ∉ D i, (∀ k ∈ s n i, ω ∉ E i k) →
         dist (f i ω) (g n i ω) ^ 2 ≤ u i + ∑ k ∈ s n i, C * Real.exp (-b*k))) :
    ∀ δ : ℝ, 0 < δ → ∃ n : ℕ, ∀ᶠ i in l,
      levyProkhorovDist ((μ i).map (f i)) ((μ i).map (g n i)) ≤ δ := by
  intro δ hδ
  have hh {d ε : ℝ} (hd' : 0 < d) (he : 0 < ε) :
      ∀ᶠ n : ℕ in atTop, ∀ S : Finset ℕ, (∀ k ∈ S, n ≤ k) →
        ∑ k ∈ S, C * Real.exp (-d*k) ≤ ε := by
    have hexp : Tendsto (fun n : ℕ => Real.exp (-d*n)) atTop (𝓝 0) := by
      simp_rw [mul_comm (-d), Real.exp_nat_mul]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (by linarith))
    have ht := (hexp.mul_const ((1-Real.exp (-d))⁻¹)).const_mul C
    simp only [zero_mul, mul_zero] at ht
    filter_upwards [ht.eventually (gt_mem_nhds he)] with n hn
    intro S hS
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (finite_band_sum hd' S hS) hC).trans (le_of_lt hn)
  obtain ⟨n, hn, hn₁, hn₂⟩ :=
    (h.and ((hh ha (show 0 < δ/2 by positivity)).and
      (hh hb (show 0 < δ^2/2 by positivity)))).exists
  refine ⟨n, ?_⟩
  filter_upwards [hn, hd.eventually (gt_mem_nhds (show 0 < δ/2 by positivity)),
    hu.eventually (gt_mem_nhds (show 0 < δ^2/2 by positivity))] with i hi hD hu'
  obtain ⟨hs, he, hgood⟩ := hi
  refine band_law_bound (hf i) (hg n i) (s n i) (E i) (D i)
    (fun k => C * Real.exp (-b*k)) (fun k => C * Real.exp (-a*k))
    (u i) ((μ i).real (D i)) he le_rfl hgood hδ ?_ ?_
  · exact (add_le_add (le_of_lt hD) (hn₁ _ hs)).trans_eq (by ring)
  · exact (add_lt_add_of_lt_of_le hu' (hn₂ _ hs)).trans_eq (by ring)

end Critical



