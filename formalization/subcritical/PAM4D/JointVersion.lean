import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Tactic.NormNum

/-!
# Jointly measurable modifications

Summable approximation errors are sufficient for a jointly measurable
version. The exceptional null set may depend on the index, as required
for a modification. A separable metric index admits measurable step
approximations with jointly measurable samples.
-/

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal Topology

noncomputable section

namespace PAM4D

section Summable

variable {T Ω : Type*} [MeasurableSpace T] [MeasurableSpace Ω]

/-- Take the pointwise limsup of the measurable approximants. Borel–Cantelli
identifies that limsup with the prescribed field almost surely at each index. -/
theorem exists_jointlyMeasurable_version_of_summable_errors (μ : Measure Ω)
    {X : T → Ω → ℝ} {Y : ℕ → T × Ω → ℝ} {r : ℕ → ℝ}
    (hY : ∀ n, Measurable (Y n)) (hr : Tendsto r atTop (𝓝 0))
    (herror : ∀ t, (∑' n, μ {ω | r n < dist (Y n (t, ω)) (X t ω)}) ≠ ∞) :
    ∃ Z : T × Ω → ℝ, Measurable Z ∧ ∀ t, (fun ω ↦ Z (t, ω)) =ᵐ[μ] X t := by
  let Z (z : T × Ω) := limsup (fun n ↦ Y n z) atTop
  refine ⟨Z, Measurable.limsup hY, fun t ↦ ?_⟩
  filter_upwards [ae_eventually_not_mem (herror t)] with ω hω
  have hdist : Tendsto (fun n ↦ dist (Y n (t, ω)) (X t ω)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hr
      (Eventually.of_forall fun _ ↦ dist_nonneg)
      (hω.mono fun _ hn ↦ le_of_not_gt hn)
  exact (tendsto_iff_dist_tendsto_zero.mpr hdist).limsup_eq

/-- The same criterion using a single summable numerical majorant for all
indices. The function being modified need not already be jointly measurable. -/
theorem exists_jointlyMeasurable_version_of_error_majorant (μ : Measure Ω)
    {X : T → Ω → ℝ} {Y : ℕ → T × Ω → ℝ} {r : ℕ → ℝ} {a : ℕ → ℝ≥0∞}
    (hY : ∀ n, Measurable (Y n)) (hr : Tendsto r atTop (𝓝 0)) (ha : (∑' n, a n) < ∞)
    (herror : ∀ t n, μ {ω | r n < dist (Y n (t, ω)) (X t ω)} ≤ a n) :
    ∃ Z : T × Ω → ℝ, Measurable Z ∧ ∀ t, (fun ω ↦ Z (t, ω)) =ᵐ[μ] X t :=
  exists_jointlyMeasurable_version_of_summable_errors μ hY hr
    (fun t ↦ ((ENNReal.tsum_le_tsum (herror t)).trans_lt ha).ne)

/-- Two jointly measurable modifications that agree almost surely on every
section agree almost everywhere for any independent product sampling law. -/
theorem jointlyMeasurable_versions_ae_prod {μ : Measure T} {ν : Measure Ω} [SFinite ν]
    {Z Z' : T × Ω → ℝ} (hZ : Measurable Z) (hZ' : Measurable Z')
    (heq : ∀ t, (fun ω ↦ Z (t, ω)) =ᵐ[ν] (fun ω ↦ Z' (t, ω))) :
    Z =ᵐ[μ.prod ν] Z' := by
  have hset : MeasurableSet {z | Z z = Z' z} :=
    (isClosed_eq (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ))
      continuous_snd).measurableSet.preimage (hZ.prodMk hZ')
  exact (Measure.ae_prod_iff_ae_ae hset).mpr (Eventually.of_forall heq)

end Summable

section ContinuousVersion

variable {T Ω : Type*} [TopologicalSpace T] [CompactSpace T]
  [MeasurableSpace T] [MeasurableSpace Ω]

/-- A summable tail bound on the uniform distances between consecutive
    continuous approximants upgrades a joint version to almost surely
    continuous sample paths. The sectionwise errors identify its law. -/
theorem exists_continuous_joint_version_of_approximants (μ : Measure Ω)
    {X : T → Ω → ℝ} {Y : ℕ → Ω → C(T, ℝ)} {r b : ℕ → ℝ}
    (hY : ∀ n, Measurable (fun z : T × Ω => Y n z.2 z.1)) (hr : Tendsto r atTop (𝓝 0))
    (hError : ∀ t, (∑' n, μ {ω | r n < dist (Y n ω t) (X t ω)}) ≠ ∞)
    (hb : ∀ n, 0 ≤ b n) (hbSum : Summable b)
    (hStep : (∑' n, μ {ω | b n < dist (Y n ω) (Y (n + 1) ω)}) ≠ ∞) :
    ∃ Z : T × Ω → ℝ, Measurable Z ∧
      (∀ t, (fun ω => Z (t, ω)) =ᵐ[μ] X t) ∧
      ∀ᵐ ω ∂μ, Continuous (fun t => Z (t, ω)) := by
  let Z (z : T × Ω) := limsup (fun n => Y n z.2 z.1) atTop
  refine ⟨Z, Measurable.limsup hY, ?_, ?_⟩
  · intro t
    filter_upwards [ae_eventually_not_mem (hError t)] with ω hω
    have hdist : Tendsto (fun n => dist (Y n ω t) (X t ω)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hr
        (.of_forall fun _ => dist_nonneg) (hω.mono fun _ hn => le_of_not_gt hn)
    exact (tendsto_iff_dist_tendsto_zero.mpr hdist).limsup_eq
  · filter_upwards [ae_eventually_not_mem hStep] with ω hω
    obtain ⟨N, hN⟩ := eventually_atTop.1 hω
    let F (n : ℕ) := Y (max n N) ω
    have hDist (n : ℕ) : dist (F n) (F (n + 1)) ≤ b n := by
      by_cases hn : N ≤ n
      · simpa only [F, max_eq_left hn, max_eq_left (hn.trans (Nat.le_succ n))] using le_of_not_gt (hN n hn)
      · have hn' : n + 1 ≤ N := by omega
        simpa [F, max_eq_right (not_le.mp hn).le, max_eq_right hn'] using hb n
    obtain ⟨f, hf⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_dist_le_of_summable b hDist hbSum)
    have hlim : Tendsto (fun n => Y n ω) atTop (𝓝 f) := hf.congr' <|
      eventually_atTop.2 ⟨N, fun n hn => by simp [F, max_eq_left hn]⟩
    have heq (t : T) : Z (t, ω) = f t := by
      have h := tendsto_iff_dist_tendsto_zero.mp hlim
      have hPoint : Tendsto (fun n => dist (Y n ω t) (f t)) atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
          (.of_forall fun _ => dist_nonneg) (.of_forall fun _ => ContinuousMap.dist_apply_le_dist t)
      exact (tendsto_iff_dist_tendsto_zero.mpr hPoint).limsup_eq
    simpa only [heq] using f.continuous

end ContinuousVersion

section DenseStep

variable {T Ω E : Type*} [PseudoMetricSpace T] [MeasurableSpace T] [OpensMeasurableSpace T]
  [MeasurableSpace Ω] [MeasurableSpace E]

omit [MeasurableSpace T] [OpensMeasurableSpace T] in
private theorem exists_near_denseIndex {q : ℕ → T} (hq : DenseRange q)
    {δ : ℝ} (hδ : 0 < δ) (t : T) : ∃ k, dist t (q k) < δ :=
  Metric.denseRange_iff.mp hq t δ hδ

/-- Step projection to the first point of the dense sequence within
the prescribed radius. First choice avoids the need for an attained nearest point. -/
def denseStep {q : ℕ → T} (hq : DenseRange q) {δ : ℝ} (hδ : 0 < δ) (t : T) : T := by
  classical
  exact q (Nat.find (exists_near_denseIndex hq hδ t))

omit [MeasurableSpace T] [OpensMeasurableSpace T] in
theorem denseStep_dist_lt {q : ℕ → T} (hq : DenseRange q)
    {δ : ℝ} (hδ : 0 < δ) (t : T) :
    dist t (denseStep hq hδ t) < δ := by
  classical
  exact Nat.find_spec (exists_near_denseIndex hq hδ t)

theorem measurable_denseStep {q : ℕ → T} (hq : DenseRange q) {δ : ℝ} (hδ : 0 < δ) :
    Measurable (denseStep hq hδ) := by
  classical
  exact Measurable.find (f := fun k _ ↦ q k) (fun _ ↦ measurable_const)
    (fun k ↦ (isOpen_lt (continuous_id.dist continuous_const) continuous_const).measurableSet)
    (exists_near_denseIndex hq hδ)

/-- Evaluating a process at the selected dense point is jointly measurable
from measurability of the sections at the dense points alone. -/
theorem measurable_denseStep_process {q : ℕ → T} (hq : DenseRange q)
    {δ : ℝ} (hδ : 0 < δ) {X : T → Ω → E}
    (hX : ∀ k, Measurable (X (q k))) :
    Measurable (fun z : T × Ω ↦ X (denseStep hq hδ z.1) z.2) := by
  classical
  refine Measurable.find (f := fun k (z : T × Ω) ↦ X (q k) z.2)
    (fun k ↦ (hX k).comp measurable_snd) ?_ (fun z ↦ exists_near_denseIndex hq hδ z.1)
  intro k
  have ho : IsOpen {t : T | dist t (q k) < δ} :=
    isOpen_lt (continuous_id.dist continuous_const) continuous_const
  exact ho.measurableSet.preimage measurable_fst

/-- A separably indexed stochastic process with controlled increments
has a jointly measurable modification. One may choose different spatial
and probability tolerances at each step. -/
theorem exists_jointlyMeasurable_version_of_dense_increments [SeparableSpace T] [Nonempty T]
    (μ : Measure Ω) {X : T → Ω → ℝ} {δ r : ℕ → ℝ} {a : ℕ → ℝ≥0∞}
    (hX : ∀ t, Measurable (X t)) (hδ : ∀ n, 0 < δ n)
    (hr : Tendsto r atTop (𝓝 0)) (ha : (∑' n, a n) < ∞)
    (hincrements : ∀ n t s, dist t s < δ n →
      μ {ω | r n < dist (X s ω) (X t ω)} ≤ a n) :
    ∃ Z : T × Ω → ℝ, Measurable Z ∧ ∀ t, (fun ω ↦ Z (t, ω)) =ᵐ[μ] X t := by
  let q := denseSeq T
  have hq : DenseRange q := denseRange_denseSeq T
  let Y (n : ℕ) (z : T × Ω) := X (denseStep hq (hδ n) z.1) z.2
  have hY (n : ℕ) : Measurable (Y n) :=
    measurable_denseStep_process hq (hδ n) (fun k ↦ hX (q k))
  exact exists_jointlyMeasurable_version_of_error_majorant μ hY hr ha
    (fun t n ↦ hincrements n t _ (denseStep_dist_lt hq (hδ n) t))

/-- Square-integrable Lipschitz increments provide the summable errors
required by the measurable-version criterion. Here the spatial approximation
radius is the square of the probability comparison threshold. -/
theorem exists_jointlyMeasurable_version_of_L2_increments [SeparableSpace T] [Nonempty T]
    (μ : Measure Ω) {X : T → Ω → ℝ} {C : ℝ≥0∞}
    (hX : ∀ t, Measurable (X t)) (hC : C < ∞)
    (hL2 : ∀ t s, (∫⁻ ω, ENNReal.ofReal (dist (X s ω) (X t ω) ^ 2) ∂μ) ≤
      C * ENNReal.ofReal (dist t s ^ 2)) :
    ∃ Z : T × Ω → ℝ, Measurable Z ∧ ∀ t, (fun ω ↦ Z (t, ω)) =ᵐ[μ] X t := by
  let r (n : ℕ) := ((1 : ℝ) / 2) ^ n
  let δ (n : ℕ) := r n ^ 2
  let a (n : ℕ) := C * ENNReal.ofReal (r n ^ 2)
  have hr₀ (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hr : Tendsto r atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hsum : Summable (fun n : ℕ ↦ r n ^ 2) := by
    have hid (n : ℕ) : r n ^ 2 = (((1 : ℝ) / 2) ^ 2) ^ n := by
      dsimp [r]
      rw [← pow_mul, mul_comm n 2, pow_mul]
    simp_rw [hid]
    exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have ha : (∑' n, a n) < ∞ := by
    dsimp [a]
    rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum]
    exact ENNReal.mul_lt_top hC ENNReal.ofReal_lt_top
  refine exists_jointlyMeasurable_version_of_dense_increments μ hX
    (δ := δ) (fun n ↦ sq_pos_of_pos (hr₀ n)) hr ha ?_
  intro n t s hts
  let f (ω : Ω) := ENNReal.ofReal (dist (X s ω) (X t ω) ^ 2)
  let q := ENNReal.ofReal (r n ^ 2)
  have hq : q ≠ 0 := (ENNReal.ofReal_pos.mpr (sq_pos_of_pos (hr₀ n))).ne'
  have hq' : q ≠ ∞ := ENNReal.ofReal_ne_top
  have hdist : Measurable (fun ω ↦ dist (X s ω) (X t ω)) :=
    continuous_dist.measurable.comp ((hX s).prodMk (hX t))
  have hf : Measurable f := ENNReal.measurable_ofReal.comp (hdist.pow_const 2)
  have hsub : {ω | r n < dist (X s ω) (X t ω)} ⊆ {ω | q ≤ f ω} := by
    intro ω hω
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hr₀ n).le (le_of_lt hω) 2)
  have hb : (∫⁻ ω, f ω ∂μ) ≤ C * q * q := by
    calc
      _ ≤ C * ENNReal.ofReal (dist t s ^ 2) := hL2 t s
      _ ≤ C * ENNReal.ofReal (δ n ^ 2) :=
        mul_le_mul_left' (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ dist_nonneg hts.le 2)) C
      _ = C * q * q := by
        change C * ENNReal.ofReal ((r n ^ 2) ^ 2) = C * q * q
        rw [ENNReal.ofReal_pow (sq_nonneg _), sq, ← mul_assoc]
  calc
    _ ≤ μ {ω | q ≤ f ω} := measure_mono hsub
    _ ≤ (∫⁻ ω, f ω ∂μ) / q := meas_ge_le_lintegral_div hf.aemeasurable hq hq'
    _ ≤ C * q * q / q := ENNReal.div_le_div_right hb q
    _ = a n := ENNReal.mul_div_cancel_right hq hq'

/-- The same criterion expressed with ordinary second-moment integrals. -/
theorem exists_jointlyMeasurable_version_of_integral_increments
    [SeparableSpace T] [Nonempty T] (μ : Measure Ω) {X : T → Ω → ℝ} {C : ℝ}
    (hX : ∀ t, Measurable (X t)) (hC : 0 ≤ C)
    (hint : ∀ t s, Integrable (fun ω ↦ dist (X s ω) (X t ω) ^ 2) μ)
    (hL2 : ∀ t s, (∫ ω, dist (X s ω) (X t ω) ^ 2 ∂μ) ≤ C * dist t s ^ 2) :
    ∃ Z : T × Ω → ℝ, Measurable Z ∧ ∀ t, (fun ω ↦ Z (t, ω)) =ᵐ[μ] X t := by
  refine exists_jointlyMeasurable_version_of_L2_increments μ hX
     (C := ENNReal.ofReal C) ENNReal.ofReal_lt_top ?_
  intro t s
  rw [← ofReal_integral_eq_lintegral_ofReal (hint t s) (Eventually.of_forall fun _ ↦ sq_nonneg _),
    ← ENNReal.ofReal_mul hC]
  exact ENNReal.ofReal_le_ofReal (hL2 t s)

end DenseStep

end PAM4D
