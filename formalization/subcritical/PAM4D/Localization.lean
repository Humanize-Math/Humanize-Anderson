import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open MeasureTheory Set
open scoped BigOperators ENNReal

noncomputable section

namespace PAM4D

abbrev Grid (n : ℕ) := Fin n → ℤ
abbrev Coordinates (n : ℕ) := Fin n → ℝ

def gridPoint {n : ℕ} (mesh : ℝ) (k : Grid n) : Coordinates n :=
  fun j => mesh * (k j : ℝ)

def gridIndex {n : ℕ} (mesh : ℝ) (x : Coordinates n) : Grid n :=
  fun j => ⌊x j / mesh⌋

def gridCell {n : ℕ} (mesh : ℝ) (k : Grid n) : Set (Coordinates n) :=
  gridIndex mesh ⁻¹' {k}

private theorem gridCell_eq_pi {n : ℕ} {mesh : ℝ} (hmesh : 0 < mesh) (k : Grid n) :
    gridCell mesh k = pi univ (fun j => Ico (mesh * (k j : ℝ)) (mesh * ((k j : ℝ) + 1))) := by
  ext x
  simp only [gridCell, mem_preimage, mem_singleton_iff, mem_pi, mem_univ, true_implies,
    mem_Ico, funext_iff]
  apply forall_congr'
  intro j
  rw [gridIndex, Int.floor_eq_iff, le_div_iff₀ hmesh, div_lt_iff₀ hmesh, mul_comm _ mesh,
    mul_comm ((k j : ℝ) + 1) mesh]

theorem measurable_gridCell {n : ℕ} {mesh : ℝ} (hmesh : 0 < mesh) (k : Grid n) :
    MeasurableSet (gridCell mesh k) := by
  rw [gridCell_eq_pi hmesh]
  exact MeasurableSet.pi (to_countable _) (fun _ _ => measurableSet_Ico)

theorem volume_gridCell {n : ℕ} {mesh : ℝ} (hmesh : 0 < mesh) (k : Grid n) :
    volume (gridCell mesh k) = ENNReal.ofReal (mesh ^ n) := by
  rw [gridCell_eq_pi hmesh, volume_pi_pi]
  simp only [Real.volume_Ico,
    show ∀ j : Fin n, mesh * ((k j : ℝ) + 1) - mesh * (k j : ℝ) = mesh from fun j => by ring,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_pow hmesh.le]

theorem norm_sub_gridPoint_le {n : ℕ} {mesh : ℝ} (hmesh : 0 < mesh)
    {k : Grid n} {x : Coordinates n} (hx : x ∈ gridCell mesh k) :
    ‖x - gridPoint mesh k‖ ≤ mesh := by
  rw [gridCell_eq_pi hmesh] at hx
  apply (pi_norm_le_iff_of_nonneg hmesh.le).mpr
  intro j
  have hj := (mem_pi.mp hx) j (mem_univ _)
  change |x j - mesh * (k j : ℝ)| ≤ mesh
  exact abs_le.mpr ⟨by linarith [hj.1], by linarith [hj.2]⟩

/-- A fundamental cell with Lebesgue measure, which realizes integration on
the periodic quotient without renormalizing its volume. -/
def periodCell {n : ℕ} (L : ℝ) : Set (Coordinates n) := gridCell L 0

theorem periodCell_measurable {n : ℕ} {L : ℝ} (hL : 0 < L) :
    MeasurableSet (periodCell (n := n) L) := measurable_gridCell hL 0

theorem periodCell_eq_pi {n : ℕ} {L : ℝ} (hL : 0 < L) :
    periodCell (n := n) L = pi univ (fun _ => Ico (0 : ℝ) L) := by
  unfold periodCell
  rw [gridCell_eq_pi hL]
  simp

theorem periodCell_volume {n : ℕ} {L : ℝ} (hL : 0 < L) :
    volume (periodCell (n := n) L) = ENNReal.ofReal (L ^ n) := volume_gridCell hL 0

@[simp] theorem gridPoint_zero {n : ℕ} (L : ℝ) : gridPoint (n := n) L 0 = 0 := by
  funext j
  simp [gridPoint]

theorem gridPoint_add {n : ℕ} (L : ℝ) (i j : Grid n) :
    gridPoint L (i + j) = gridPoint L i + gridPoint L j := by
  funext p
  simp [gridPoint, mul_add]

private theorem gridCell_image_periodCell {n : ℕ} {L : ℝ} (hL : 0 < L) (k : Grid n) :
    (fun x => x + gridPoint L k) '' periodCell L = gridCell L k := by
  unfold periodCell
  rw [gridCell_eq_pi hL, gridCell_eq_pi hL]
  ext x
  simp only [mem_pi, mem_univ, true_implies, mem_Ico, Pi.zero_apply, Int.cast_zero, mul_zero, zero_add,
    Set.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩ j
    have hj := hy j
    change L * (k j : ℝ) ≤ y j + L * (k j : ℝ) ∧
      y j + L * (k j : ℝ) < L * ((k j : ℝ) + 1)
    constructor <;> linarith [hj.1, hj.2]
  · intro hx
    refine ⟨x - gridPoint L k, ?_, sub_add_cancel _ _⟩
    intro j
    have hj := hx j
    change 0 ≤ x j - L * (k j : ℝ) ∧ x j - L * (k j : ℝ) < L * 1
    constructor <;> linarith [hj.1, hj.2]

/-- Periodization of a nonnegative measurable function. -/
def periodize {n : ℕ} (L : ℝ) (f : Coordinates n → ℝ≥0∞) (x : Coordinates n) : ℝ≥0∞ :=
  ∑' k : Grid n, f (x + gridPoint L k)

theorem periodize_measurable {n : ℕ} (L : ℝ) {f : Coordinates n → ℝ≥0∞}
    (hf : Measurable f) : Measurable (periodize L f) :=
  Measurable.ennreal_tsum (fun _ => hf.comp (measurable_id.add_const _))

theorem periodize_add_gridPoint {n : ℕ} (L : ℝ) (f : Coordinates n → ℝ≥0∞)
    (x : Coordinates n) (i : Grid n) : periodize L f (x + gridPoint L i) = periodize L f x := by
  unfold periodize
  simp_rw [add_assoc, ← gridPoint_add]
  exact (Equiv.addLeft i).tsum_eq (fun k : Grid n => f (x + gridPoint L k))

/-- A signed integral can be computed by summing its finitely many
nonzero translated contributions on one fundamental cell. -/
theorem integral_grid_translates {n : ℕ} {L : ℝ} (hL : 0 < L)
    (f : Coordinates n → ℂ) (hf : Integrable f) (S : Finset (Grid n))
    (hS : ∀ k ∉ S, ∀ x ∈ periodCell L, f (x + gridPoint L k) = 0) :
    (∫ x in periodCell L, ∑ k ∈ S, f (x + gridPoint L k)) = ∫ x, f x := by
  have hDisjoint : Pairwise (fun i j : Grid n => Disjoint (gridCell L i) (gridCell L j)) := by
    intro i j hij
    exact disjoint_left.mpr fun x hi hj => hij (hi.symm.trans hj)
  have hUnion : (⋃ k : Grid n, gridCell L k) = univ := eq_univ_of_forall fun x =>
    mem_iUnion.mpr ⟨gridIndex L x, rfl⟩
  have hTrans (k : Grid n) : (∫ x in gridCell L k, f x) = ∫ x in periodCell L, f (x + gridPoint L k) := by
    rw [← gridCell_image_periodCell hL k]
    exact (measurePreserving_add_right volume (gridPoint L k)).setIntegral_image_emb
      (MeasurableEquiv.addRight (gridPoint L k)).measurableEmbedding f (periodCell L)
  have hOutside (k : Grid n) (hk : k ∉ S) : (∫ x in gridCell L k, f x) = 0 := by
    rw [hTrans]
    exact (setIntegral_congr_fun (periodCell_measurable hL) (g := fun _ => 0) (hS k hk)).trans (by simp)
  have hPartition := integral_iUnion (fun k : Grid n => measurable_gridCell hL k) hDisjoint
    (hf.integrableOn (s := ⋃ k : Grid n, gridCell L k))
  rw [hUnion, Measure.restrict_univ, tsum_eq_sum hOutside] at hPartition
  have hI (k : Grid n) : IntegrableOn (fun x => f (x + gridPoint L k)) (periodCell L) := by
    have h := (measurePreserving_add_right volume (gridPoint L k)).integrable_comp_emb
      (MeasurableEquiv.addRight (gridPoint L k)).measurableEmbedding (g := f)
    exact (h.mpr hf).integrableOn
  rw [integral_finset_sum _ (fun k _ => hI k)]
  simp_rw [← hTrans]
  exact hPartition.symm

/-- Unfolding the periodized integral is exact for every nonnegative integrand. -/
theorem lintegral_periodize {n : ℕ} {L : ℝ} (hL : 0 < L) {f : Coordinates n → ℝ≥0∞}
    (hf : Measurable f) : (∫⁻ x in periodCell L, periodize L f x) = ∫⁻ x, f x := by
  have hdisj : Pairwise (fun i j : Grid n => Disjoint (gridCell L i) (gridCell L j)) := by
    intro i j hij
    exact disjoint_left.mpr fun x hi hj => hij (hi.symm.trans hj)
  have hUnion : (⋃ k : Grid n, gridCell L k) = univ := eq_univ_of_forall fun x =>
    mem_iUnion.mpr ⟨gridIndex L x, rfl⟩
  unfold periodize
  have hmf (k : Grid n) : AEMeasurable (fun x => f (x + gridPoint L k))
      (volume.restrict (periodCell L)) :=
    (hf.comp (measurable_id.add_const (gridPoint L k))).aemeasurable
  rw [lintegral_tsum hmf]
  calc
    _ = ∑' k : Grid n, ∫⁻ x in gridCell L k, f x := by
      apply tsum_congr
      intro k
      have h := (measurePreserving_add_right volume (gridPoint L k)).setLIntegral_comp_emb
        (MeasurableEquiv.addRight (gridPoint L k)).measurableEmbedding f (periodCell L)
      rw [gridCell_image_periodCell hL] at h
      exact h
    _ = _ := by
      rw [← lintegral_iUnion (measurable_gridCell hL) hdisj, hUnion, setLIntegral_univ]

/-- Weighted periodization (`uvl:weighted-periodization`). `w` is any
periodic distance weight dominated by `W` on each Euclidean lift. -/
theorem lintegral_periodize_weighted_le {n : ℕ} {L : ℝ} (hL : 0 < L)
    (w W f : Coordinates n → ℝ≥0∞) (hW : Measurable W) (hf : Measurable f)
    (hweight : ∀ x (k : Grid n), w x ≤ W (x + gridPoint L k)) :
    (∫⁻ x in periodCell L, w x * periodize L f x) ≤ ∫⁻ x, W x * f x := by
  rw [← lintegral_periodize hL (hW.mul hf)]
  apply lintegral_mono
  intro x
  change w x * (∑' k : Grid n, f (x + gridPoint L k)) ≤
    ∑' k : Grid n, W (x + gridPoint L k) * f (x + gridPoint L k)
  rw [← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun k => mul_le_mul_right' (hweight x k) _

/-- Unfolding a complex integrable kernel on a fundamental cell. Absolute
integrability of the series is obtained from the nonnegative unfolding. -/
theorem integral_complex_periodize {n : ℕ} {L : ℝ} (hL : 0 < L) {f : Coordinates n → ℂ}
    (hf : Measurable f) (hfi : Integrable f) :
    (∫ x in periodCell L, ∑' k : Grid n, f (x + gridPoint L k)) = ∫ x, f x := by
  let g := fun k : Grid n => fun x => f (x + gridPoint L k)
  have hg (k : Grid n) : Measurable (g k) := hf.comp (measurable_id.add_const _)
  have hnorm : (∑' k, ∫⁻ x in periodCell L, ‖g k x‖ₑ) ≠ ∞ := by
    rw [← lintegral_tsum (fun k => (hg k).enorm.aemeasurable)]
    change (∫⁻ x in periodCell L, periodize L (fun x => ‖f x‖ₑ) x) ≠ ∞
    rw [lintegral_periodize hL hf.enorm]
    exact (hasFiniteIntegral_iff_enorm.mp hfi.hasFiniteIntegral).ne
  change (∫ x in periodCell L, ∑' k, g k x) = _
  rw [integral_tsum (fun k => (hg k).aestronglyMeasurable) hnorm]
  have hdisj : Pairwise (fun i j : Grid n => Disjoint (gridCell L i) (gridCell L j)) := by
    intro i j hij
    exact disjoint_left.mpr fun x hi hj => hij (hi.symm.trans hj)
  have hUnion : (⋃ k : Grid n, gridCell L k) = univ := eq_univ_of_forall fun x =>
    mem_iUnion.mpr ⟨gridIndex L x, rfl⟩
  calc
    _ = ∑' k : Grid n, ∫ x in gridCell L k, f x := by
      apply tsum_congr
      intro k
      let a := gridPoint L k
      let e := MeasurableEquiv.addRight a
      have hmap : Measure.map e (volume.restrict (periodCell L)) = volume.restrict (gridCell L k) := by
        rw [← gridCell_image_periodCell hL]
        change Measure.map e (volume.restrict (periodCell L)) = volume.restrict (e '' periodCell L)
        have hvol : Measure.map e volume = volume := (measurePreserving_add_right volume a).map_eq
        conv_rhs => rw [← hvol, e.measurableEmbedding.restrict_map, Set.preimage_image_eq _ e.injective]
      rw [← hmap, integral_map_equiv]
      rfl
    _ = _ := by
      rw [← integral_iUnion (measurable_gridCell hL) hdisj hfi.integrableOn, hUnion, setIntegral_univ]

private def bracketDecay {n : ℕ} (s : ℝ) (x : Coordinates n) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ (-s / 2))

private theorem measurable_bracketDecay {n : ℕ} (s : ℝ) :
    Measurable (bracketDecay (n := n) s) := by
  unfold bracketDecay
  fun_prop

private theorem bracketDecay_compare {n : ℕ} {s bound : ℝ} (hs : 0 ≤ s) (hbound : 0 ≤ bound)
    {x v u : Coordinates n} (hnear : ‖x - v‖ ≤ bound) :
    bracketDecay s (v - u) ≤ ENNReal.ofReal ((2 + 2 * bound ^ 2) ^ (s / 2)) *
      bracketDecay s (x - u) := by
  let a := ‖v - u‖
  let b := ‖x - u‖
  let C := 2 + 2 * bound ^ 2
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have hC : 0 < C := by dsimp [C]; positivity
  have htri' : ‖x - u‖ ≤ ‖x - v‖ + ‖v - u‖ := by
    rw [← sub_add_sub_cancel x v u]
    exact norm_add_le _ _
  have htri : b ≤ a + bound := by dsimp [a, b]; linarith
  have hsq : b ^ 2 ≤ 2 * a ^ 2 + 2 * bound ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr htri) (show 0 ≤ a + bound + b by positivity),
      sq_nonneg (a - bound)]
  have hbase : 1 + b ^ 2 ≤ C * (1 + a ^ 2) := by
    dsimp [C]
    nlinarith [mul_nonneg (sq_nonneg a) (sq_nonneg bound)]
  have hpow : (C * (1 + a ^ 2)) ^ (-s / 2) ≤ (1 + b ^ 2) ^ (-s / 2) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hbase (by linarith)
  rw [Real.mul_rpow hC.le (by positivity)] at hpow
  unfold bracketDecay
  change ENNReal.ofReal ((1 + a ^ 2) ^ (-s / 2)) ≤
    ENNReal.ofReal (C ^ (s / 2)) * ENNReal.ofReal ((1 + b ^ 2) ^ (-s / 2))
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = C ^ (s / 2) * (C ^ (-s / 2) * (1 + a ^ 2) ^ (-s / 2)) := by
      rw [← mul_assoc, ← Real.rpow_add hC, show s / 2 + -s / 2 = 0 by ring,
        Real.rpow_zero, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)

/-- Shifted normalized lattice bound (`ivloc:shifted-lattice`). The grid is
represented in coordinates and the summand uses the actual Euclidean
Japanese bracket. The constant depends solely on the dimension, exponent,
and the upper bound on the mesh. -/
theorem normalized_shifted_lattice {n : ℕ} {s bound : ℝ} (hs : (n : ℝ) < s)
    (hbound : 0 ≤ bound) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ (mesh : ℝ), 0 < mesh → mesh ≤ bound →
      ∀ u : Coordinates n,
      ENNReal.ofReal (mesh ^ n) * (∑' k : Grid n,
        ENNReal.ofReal ((1 + ∑ j : Fin n, (gridPoint mesh k j - u j) ^ 2) ^ (-s / 2))) ≤ C := by
  let factor := ENNReal.ofReal ((2 + 2 * bound ^ 2) ^ (s / 2))
  let C := factor * ∫⁻ x : Coordinates n, bracketDecay s x
  have hsdim : (Module.finrank ℝ (Coordinates n) : ℝ) < s := by
    simpa [Coordinates, Module.finrank_pi] using hs
  have hfinite : (∫⁻ x : Coordinates n, bracketDecay s x) < ∞ := by
    have hI : Integrable (fun x : Coordinates n => ((1 : ℝ) + ‖x‖ ^ 2) ^ (-s / 2)) volume :=
      integrable_rpow_neg_one_add_norm_sq hsdim
    have hIntegral := hasFiniteIntegral_iff_enorm.mp hI.hasFiniteIntegral
    exact lt_of_le_of_lt (lintegral_mono fun x => Real.ofReal_le_enorm _) hIntegral
  refine ⟨C, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfinite, ?_⟩
  intro mesh hmesh hmeshBound u
  let F : Coordinates n → ℝ≥0∞ := fun x => factor * bracketDecay s (x - u)
  let cells := gridCell (n := n) mesh
  have hdisj : Pairwise (fun i j => Disjoint (cells i) (cells j)) := by
    intro i j hij
    exact disjoint_left.mpr fun x hi hj => hij (hi.symm.trans hj)
  have hUnion : (⋃ k, cells k) = univ := eq_univ_of_forall fun x =>
    mem_iUnion.mpr ⟨gridIndex mesh x, rfl⟩
  have hspos : 0 ≤ s := (Nat.cast_nonneg n).trans hs.le
  have hpoint (k : Grid n) :
      ENNReal.ofReal ((1 + ∑ j : Fin n, (gridPoint mesh k j - u j) ^ 2) ^ (-s / 2)) ≤
        bracketDecay s (gridPoint mesh k - u) := by
    let z := gridPoint mesh k - u
    have hnonneg : 0 ≤ ∑ j : Fin n, z j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hnorm : ‖z‖ ≤ Real.sqrt (∑ j : Fin n, z j ^ 2) := by
      apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
      intro j
      change |z j| ≤ Real.sqrt _
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun i _ => sq_nonneg (z i)) (Finset.mem_univ j))
    have hsq := pow_le_pow_left₀ (norm_nonneg z) hnorm 2
    rw [Real.sq_sqrt hnonneg] at hsq
    apply ENNReal.ofReal_le_ofReal
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (add_le_add_left hsq 1) (by linarith)
  calc
    _ = ∑' k : Grid n, ENNReal.ofReal (mesh ^ n) *
        ENNReal.ofReal ((1 + ∑ j : Fin n, (gridPoint mesh k j - u j) ^ 2) ^ (-s / 2)) :=
      ENNReal.tsum_mul_left.symm
    _ ≤ ∑' k, ∫⁻ x in cells k, F x := by
      apply ENNReal.tsum_le_tsum
      intro k
      let sample := ENNReal.ofReal ((1 + ∑ j : Fin n, (gridPoint mesh k j - u j) ^ 2) ^ (-s / 2))
      have hconst : (∫⁻ _ in cells k, sample) = ENNReal.ofReal (mesh ^ n) * sample := by
        rw [lintegral_const, Measure.restrict_apply_univ, volume_gridCell hmesh, mul_comm]
      change ENNReal.ofReal (mesh ^ n) * sample ≤ _
      rw [← hconst]
      apply setLIntegral_mono' (measurable_gridCell hmesh k)
      intro x hx
      exact (hpoint k).trans (bracketDecay_compare hspos hbound
        ((norm_sub_gridPoint_le hmesh hx).trans hmeshBound))
    _ = ∫⁻ x, F x := by
      rw [← lintegral_iUnion (measurable_gridCell hmesh) hdisj, hUnion, setLIntegral_univ]
    _ = C := by
      dsimp [F, C]
      have hshift : Measurable (fun x : Coordinates n => bracketDecay s (x - u)) :=
        (measurable_bracketDecay s).comp (measurable_id.sub_const u)
      rw [lintegral_const_mul _ hshift, lintegral_sub_right_eq_self (bracketDecay s) u]

/-- The paper's period convention: mesh `2π/L` and normalization `L⁻ⁿ`. -/
theorem normalized_period_lattice {n : ℕ} {s : ℝ} (hs : (n : ℝ) < s) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ (L : ℝ), 1 ≤ L → ∀ u : Coordinates n,
      ENNReal.ofReal (L⁻¹ ^ n) * (∑' k : Grid n,
        ENNReal.ofReal ((1 + ∑ j : Fin n, (gridPoint (2 * Real.pi / L) k j - u j) ^ 2) ^
          (-s / 2))) ≤ C := by
  let a := 2 * Real.pi
  have ha : 0 < a := mul_pos (by norm_num) Real.pi_pos
  obtain ⟨C, hC, hgrid⟩ := normalized_shifted_lattice hs ha.le
  let factor := ENNReal.ofReal (a⁻¹ ^ n)
  refine ⟨factor * C, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hC, ?_⟩
  intro L hL u
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hmesh : a / L ≤ a := by
    apply (div_le_iff₀ hLpos).mpr
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hL ha.le
  have hcoef : ENNReal.ofReal (L⁻¹ ^ n) = factor * ENNReal.ofReal ((a / L) ^ n) := by
    rw [show factor = ENNReal.ofReal (a⁻¹ ^ n) from rfl,
      ← ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr ha.le) _), ← mul_pow]
    congr 2
    simp [div_eq_mul_inv, ← mul_assoc, ha.ne']
  change ENNReal.ofReal (L⁻¹ ^ n) * (∑' k : Grid n,
    ENNReal.ofReal ((1 + ∑ j : Fin n, (gridPoint (a / L) k j - u j) ^ 2) ^ (-s / 2))) ≤ factor * C
  rw [hcoef, mul_assoc]
  exact mul_le_mul_left' (hgrid (a / L) (div_pos ha hLpos) hmesh u) factor

def bracketSq {n : ℕ} (u : Coordinates n) : ℝ := 1 + ∑ j : Fin n, (u j) ^ 2

private theorem bracketSq_pos {n : ℕ} (u : Coordinates n) : 0 < bracketSq u := by
  unfold bracketSq
  positivity

/-- Pointwise decay on a Fourier slice (`ivloc:slice-bound`). Writing `w`
for the sum of the two arguments retains the shifted center `w/2`. -/
theorem fourier_slice_decay {n : ℕ} (u w : Coordinates n) :
    (bracketSq u + bracketSq (w - u) - 1)⁻¹ ^ 6 ≤
      8 * (bracketSq (u - (1 / 2 : ℝ) • w))⁻¹ ^ 3 * (bracketSq w)⁻¹ ^ 3 := by
  let t := bracketSq u + bracketSq (w - u) - 1
  let a := bracketSq (u - (1 / 2 : ℝ) • w)
  let b := bracketSq w
  have ha := bracketSq_pos (u - (1 / 2 : ℝ) • w)
  have hb := bracketSq_pos w
  have hid : t =
      1 + 2 * (∑ j : Fin n, ((u - (1 / 2 : ℝ) • w) j) ^ 2) +
        (1 / 2) * (∑ j : Fin n, (w j) ^ 2) := by
    have hsum : (∑ j : Fin n, ((u j) ^ 2 + ((w - u) j) ^ 2)) =
        ∑ j : Fin n, (2 * ((u - (1 / 2 : ℝ) • w) j) ^ 2 + (1 / 2) * (w j) ^ 2) := by
      apply Finset.sum_congr rfl
      intro j _
      simp [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    change 1 + (∑ j : Fin n, (u j) ^ 2) + (1 + ∑ j : Fin n, ((w - u) j) ^ 2) - 1 = _
    linarith
  have hsum₁ : 0 ≤ ∑ j : Fin n, ((u - (1 / 2 : ℝ) • w) j) ^ 2 := by positivity
  have hsum₂ : 0 ≤ ∑ j : Fin n, (w j) ^ 2 := by positivity
  have h₁ : a ≤ t := by
    change 1 + (∑ j : Fin n, ((u - (1 / 2 : ℝ) • w) j) ^ 2) ≤ t
    rw [hid]
    linarith
  have h₂ : b ≤ 2 * t := by
    change 1 + (∑ j : Fin n, (w j) ^ 2) ≤ 2 * t
    rw [hid]
    linarith
  have ht : 0 < t := ha.trans_le h₁
  have hab : a * b ≤ 2 * t ^ 2 := calc
    a * b ≤ t * (2 * t) := mul_le_mul h₁ h₂ hb.le ht.le
    _ = _ := by ring
  change t⁻¹ ^ 6 ≤ 8 * a⁻¹ ^ 3 * b⁻¹ ^ 3
  calc
    _ = 8 * ((2 * t ^ 2) ^ 3)⁻¹ := by
      field_simp [ht.ne']
      ring
    _ ≤ 8 * ((a * b) ^ 3)⁻¹ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact inv_anti₀ (pow_pos (mul_pos ha hb) _) (pow_le_pow_left₀ (mul_nonneg ha.le hb.le) hab _)
    _ = _ := by rw [mul_pow, mul_inv, inv_pow, inv_pow, mul_assoc]

def inverseBracketPow {n : ℕ} (d : ℕ) (u : Coordinates n) : ℝ≥0∞ :=
  ENNReal.ofReal ((bracketSq u)⁻¹ ^ d)

private theorem inverseBracketPow_eq_rpow {n : ℕ} (d : ℕ) (u : Coordinates n) :
    inverseBracketPow d u = ENNReal.ofReal ((bracketSq u) ^ (-(2 * (d : ℝ)) / 2)) := by
  unfold inverseBracketPow
  rw [show -(2 * (d : ℝ)) / 2 = -(d : ℝ) by ring, Real.rpow_neg (bracketSq_pos u).le,
    Real.rpow_natCast, inv_pow]

theorem normalized_period_inverseBracketPow {n d : ℕ} (hs : (n : ℝ) < 2 * d) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ (L : ℝ), 1 ≤ L → ∀ u : Coordinates n,
      ENNReal.ofReal (L⁻¹ ^ n) *
        (∑' k : Grid n, inverseBracketPow d (gridPoint (2 * Real.pi / L) k - u)) ≤ C := by
  simpa only [inverseBracketPow_eq_rpow, bracketSq, Pi.sub_apply] using normalized_period_lattice hs

def periodFourierSlice (L : ℝ) (F : Coordinates 4 → Coordinates 4 → ℝ≥0∞)
    (κ₁ κ₂ v : Coordinates 4) : ℝ≥0∞ :=
  ENNReal.ofReal (L⁻¹ ^ 4) * ∑' k : Grid 4,
    F (κ₁ - gridPoint (2 * Real.pi / L) k) (κ₂ - v + gridPoint (2 * Real.pi / L) k)

/-- Uniform bounds for a Fourier slice and its squared normalized lattice
sum (`ivloc:slice-bound`, `ivloc:slice-square`). `A` is the weighted
supremum bound for the input Fourier amplitudes. -/
theorem fourier_slice_uniform_bounds :
    ∃ C₁ C₂ : ℝ≥0∞, C₁ < ∞ ∧ C₂ < ∞ ∧
      ∀ (F : Coordinates 4 → Coordinates 4 → ℝ≥0∞) (A : ℝ≥0∞),
      (∀ u v, F u v ≤ A * ENNReal.ofReal ((bracketSq u + bracketSq v - 1)⁻¹ ^ 6)) →
      ∀ (L : ℝ), 1 ≤ L → ∀ κ₁ κ₂ : Coordinates 4,
      (∀ v : Coordinates 4, periodFourierSlice L F κ₁ κ₂ v ≤
        C₁ * A * inverseBracketPow 3 (v - κ₁ - κ₂)) ∧
      ENNReal.ofReal (L⁻¹ ^ 4) * (∑' k : Grid 4,
        periodFourierSlice L F κ₁ κ₂ (gridPoint (2 * Real.pi / L) k) ^ 2) ≤ C₂ * A ^ 2 := by
  obtain ⟨B₁, hB₁, hsum₁⟩ := normalized_period_inverseBracketPow (n := 4) (d := 3) (by norm_num)
  obtain ⟨B₂, hB₂, hsum₂⟩ := normalized_period_inverseBracketPow (n := 4) (d := 6) (by norm_num)
  let C₁ := 8 * B₁
  have hC₁ : C₁ < ∞ := ENNReal.mul_lt_top (by norm_num) hB₁
  refine ⟨C₁, C₁ ^ 2 * B₂, hC₁, ENNReal.mul_lt_top (ENNReal.pow_lt_top hC₁) hB₂, ?_⟩
  intro F A hF L hL κ₁ κ₂
  let δ := 2 * Real.pi / L
  let volumeFactor := ENNReal.ofReal (L⁻¹ ^ 4)
  have slice (v : Coordinates 4) : periodFourierSlice L F κ₁ κ₂ v ≤
      C₁ * A * inverseBracketPow 3 (v - κ₁ - κ₂) := by
    let w := v - κ₁ - κ₂
    let shift := κ₁ + (1 / 2 : ℝ) • w
    have hpoint (k : Grid 4) :
        F (κ₁ - gridPoint δ k) (κ₂ - v + gridPoint δ k) ≤
          (8 * A * inverseBracketPow 3 w) * inverseBracketPow 3 (gridPoint δ k - shift) := by
      let p := gridPoint δ k
      let u := p - κ₁
      have h₁ : bracketSq (κ₁ - p) = bracketSq u := by
        unfold bracketSq u
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        simp only [Pi.sub_apply]
        ring
      have h₂ : bracketSq (κ₂ - v + p) = bracketSq (w - u) := by
        unfold bracketSq u w
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        simp only [Pi.sub_apply, Pi.add_apply]
        ring
      have hshift : u - (1 / 2 : ℝ) • w = p - shift := by
        ext j
        simp only [u, shift, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      calc
        _ ≤ A * ENNReal.ofReal ((bracketSq u + bracketSq (w - u) - 1)⁻¹ ^ 6) := by
          rw [← h₁, ← h₂]
          exact hF _ _
        _ ≤ A * ENNReal.ofReal (8 * (bracketSq (p - shift))⁻¹ ^ 3 * (bracketSq w)⁻¹ ^ 3) := by
          apply mul_le_mul_left' _ A
          apply ENNReal.ofReal_le_ofReal
          rw [← hshift]
          exact fourier_slice_decay u w
        _ = _ := by
          have hinv := pow_nonneg (inv_nonneg.mpr (bracketSq_pos (p - shift)).le) 3
          rw [ENNReal.ofReal_mul (mul_nonneg (by norm_num) hinv), ENNReal.ofReal_mul (by norm_num)]
          change A * (ENNReal.ofReal 8 * inverseBracketPow 3 (p - shift) * inverseBracketPow 3 w) =
            (8 * A * inverseBracketPow 3 w) * inverseBracketPow 3 (p - shift)
          have h8 : ENNReal.ofReal (8 : ℝ) = (8 : ℝ≥0∞) := by norm_num
          rw [h8]
          ac_rfl
    calc
      _ ≤ volumeFactor * (∑' k, (8 * A * inverseBracketPow 3 w) *
          inverseBracketPow 3 (gridPoint δ k - shift)) :=
        mul_le_mul_left' (ENNReal.tsum_le_tsum hpoint) volumeFactor
      _ = (8 * A * inverseBracketPow 3 w) * (volumeFactor *
          ∑' k, inverseBracketPow 3 (gridPoint δ k - shift)) := by
        rw [ENNReal.tsum_mul_left, mul_left_comm volumeFactor]
      _ ≤ (8 * A * inverseBracketPow 3 w) * B₁ := mul_le_mul_left' (hsum₁ L hL shift) _
      _ = _ := by dsimp [C₁, w]; ac_rfl
  refine ⟨slice, ?_⟩
  have hsquare (u : Coordinates 4) : (inverseBracketPow 3 u) ^ 2 = inverseBracketPow 6 u := by
    unfold inverseBracketPow
    rw [← ENNReal.ofReal_pow (pow_nonneg (inv_nonneg.mpr (bracketSq_pos u).le) 3), ← pow_mul]
  calc
    _ ≤ volumeFactor * (∑' k : Grid 4, (C₁ * A) ^ 2 *
        inverseBracketPow 6 (gridPoint δ k - (κ₁ + κ₂))) := by
      apply mul_le_mul_left' (ENNReal.tsum_le_tsum ?_) volumeFactor
      intro k
      rw [← sub_sub, ← hsquare, ← mul_pow]
      exact pow_le_pow_left' (slice (gridPoint δ k)) 2
    _ = (C₁ * A) ^ 2 * (volumeFactor *
        ∑' k : Grid 4, inverseBracketPow 6 (gridPoint δ k - (κ₁ + κ₂))) := by
      rw [ENNReal.tsum_mul_left, mul_left_comm volumeFactor]
    _ ≤ (C₁ * A) ^ 2 * B₂ := mul_le_mul_left' (hsum₂ L hL (κ₁ + κ₂)) _
    _ = _ := by rw [mul_pow]; ac_rfl

end PAM4D
