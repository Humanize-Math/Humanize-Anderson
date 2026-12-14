import PAM4D.RG
import PAM4D.Ward
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Tactic.FieldSimp

/-!
# Ultraviolet entry estimates

Leaf integration, connected pairing counts and the finite ultraviolet sum
from the growing-order Wilson estimate.
-/

open Finset MeasureTheory
open scoped ENNReal NNReal

namespace PAM4D

section TreeIntegration

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

/-- A rooted tree expressed in an order where every added vertex has a
    previous vertex as its parent. The edge weights include the spatial
    polynomial weight. -/
inductive UVKernelTree : ℕ → Type _
  | root : UVKernelTree 0
  | attach {n : ℕ} (tree : UVKernelTree n) (parent : Fin (n + 1))
      (kernel : X → X → ℝ≥0∞) : UVKernelTree (n + 1)

/-- The nonanchor integrations, from the last leaf added back to the root. -/
noncomputable def uvIteratedIntegral : (n : ℕ) → ((Fin (n + 1) → X) → ℝ≥0∞) → X → ℝ≥0∞
  | 0, f, x => f (fun _ => x)
  | n + 1, f, x => uvIteratedIntegral n (fun z => ∫⁻ y, f (Fin.snoc z y) ∂μ) x

/-- Pointwise product of edge kernels. -/
noncomputable def UVKernelTree.integrand : {n : ℕ} → UVKernelTree (X := X) n →
    (Fin (n + 1) → X) → ℝ≥0∞
  | 0, .root, _ => 1
  | _ + 1, .attach T p W, z => T.integrand (Fin.init z) * W (Fin.init z p) (z (Fin.last _))

/-- A recursive certificate of one-edge bounds, obtained from the weighted
    kernel integrals on the torus. -/
inductive UVKernelTree.Bounds (μ : Measure X) : {n : ℕ} → UVKernelTree (X := X) n → ℝ≥0 → Prop
  | root : UVKernelTree.Bounds μ .root 1
  | attach {n : ℕ} {T : UVKernelTree (X := X) n} {p : Fin (n + 1)}
      {W : X → X → ℝ≥0∞} {A B : ℝ≥0}
      (hT : UVKernelTree.Bounds μ T A) (hW : ∀ x, Measurable (W x))
      (hB : ∀ x, (∫⁻ y, W x y ∂μ) ≤ B) :
      UVKernelTree.Bounds μ (.attach T p W) (A * B)

lemma uvIteratedIntegral_mono {n : ℕ} {f g : (Fin (n + 1) → X) → ℝ≥0∞}
    (hfg : ∀ z, f z ≤ g z) (x : X) :
    uvIteratedIntegral μ n f x ≤ uvIteratedIntegral μ n g x := by
  induction n with
  | zero => exact hfg _
  | succ n ih =>
    simp only [uvIteratedIntegral]
    apply ih
    intro z
    exact lintegral_mono (fun y => hfg (Fin.snoc z y))

lemma uvIteratedIntegral_const_mul {n : ℕ} (c : ℝ≥0) (f : (Fin (n + 1) → X) → ℝ≥0∞)
    (x : X) : uvIteratedIntegral μ n (fun z => (c : ℝ≥0∞) * f z) x =
      (c : ℝ≥0∞) * uvIteratedIntegral μ n f x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [uvIteratedIntegral, lintegral_const_mul' (c : ℝ≥0∞) _ ENNReal.coe_ne_top]
    exact ih _

/-- Each new leaf integrates against its unique edge, giving the product
    of the weighted edge masses at every fixed anchor. -/
theorem uvKernelTree_integral_le {n : ℕ} {T : UVKernelTree (X := X) n} {C : ℝ≥0}
    (h : UVKernelTree.Bounds μ T C) (x : X) :
    uvIteratedIntegral μ n T.integrand x ≤ (C : ℝ≥0∞) := by
  induction h with
  | root => simp [uvIteratedIntegral, UVKernelTree.integrand]
  | @attach n T p W A B hT hW hB ih =>
    simp only [uvIteratedIntegral, UVKernelTree.integrand, Fin.init_snoc, Fin.snoc_last,
      lintegral_const_mul _ (hW _), ENNReal.coe_mul]
    calc
      _ ≤ uvIteratedIntegral μ n (fun z => (B : ℝ≥0∞) * T.integrand z) x := by
        apply uvIteratedIntegral_mono
        intro z
        rw [mul_comm (B : ℝ≥0∞)]
        exact mul_le_mul_left' (hB (z p)) _
      _ = (B : ℝ≥0∞) * uvIteratedIntegral μ n T.integrand x := uvIteratedIntegral_const_mul μ _ _ _
      _ ≤ _ := by rw [mul_comm (A : ℝ≥0∞)]; exact mul_le_mul_left' ih _

variable [PseudoMetricSpace X]

/-- Product of `1 + distance` along the retained edges. -/
noncomputable def UVKernelTree.distanceProduct : {n : ℕ} → UVKernelTree (X := X) n →
    (Fin (n + 1) → X) → ℝ
  | 0, .root, _ => 1
  | _ + 1, .attach T p _, z =>
      T.distanceProduct (Fin.init z) * (1 + dist (Fin.init z p) (z (Fin.last _)))

omit [MeasurableSpace X] in
theorem uvDistanceProduct_ge_one {n : ℕ} (T : UVKernelTree (X := X) n) (z : Fin (n + 1) → X) :
    1 ≤ T.distanceProduct z := by
  induction T with
  | root => exact le_rfl
  | @attach n T p W ih =>
    have h := ih (Fin.init z)
    have hdist : 1 ≤ 1 + dist (Fin.init z p) (z (Fin.last _)) := le_add_of_nonneg_right dist_nonneg
    calc
      _ = 1 * 1 := by ring
      _ ≤ _ := mul_le_mul h hdist zero_le_one (zero_le_one.trans h)

omit [MeasurableSpace X] in
/-- The spatial diameter is absorbed by the weighted edge product, with
    coefficient one and independently of the size of the tree. -/
theorem uvDistanceProduct_controls_pair {n : ℕ} (T : UVKernelTree (X := X) n)
    (z : Fin (n + 1) → X) (i j : Fin (n + 1)) :
    1 + dist (z i) (z j) ≤ T.distanceProduct z := by
  induction T with
  | root =>
    have hij : i = j := Fin.ext (by have hi := i.isLt; have hj := j.isLt; omega)
    rw [hij, dist_self, add_zero]
    exact le_rfl
  | @attach n T p W ih =>
    let x := Fin.init z
    let y := z (Fin.last (n + 1))
    have hP : 0 ≤ T.distanceProduct x := zero_le_one.trans (uvDistanceProduct_ge_one T x)
    have hD (i : Fin (n + 1)) :
        1 + dist (x i) y ≤ T.distanceProduct x * (1 + dist (x p) y) := by
      have hΔ := dist_triangle (x i) (x p) y
      have h₁ : 0 ≤ dist (x i) (x p) := dist_nonneg
      have h₂ : 0 ≤ dist (x p) y := dist_nonneg
      calc
        _ ≤ (1 + dist (x i) (x p)) * (1 + dist (x p) y) :=
          by nlinarith only [hΔ, mul_nonneg h₁ h₂]
        _ ≤ _ := mul_le_mul_of_nonneg_right (ih x i p) (by positivity)
    refine Fin.lastCases ?_ (fun i => ?_) i
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · rw [dist_self, add_zero]
        exact uvDistanceProduct_ge_one _ _
      · rw [dist_comm]
        exact hD j
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · exact hD i
      · apply (ih x i j).trans
        exact le_mul_of_one_le_right hP (le_add_of_nonneg_right dist_nonneg)

/-- Diameter over the finite set of vertices. Exterior vertices have
    smaller diameter by the same pairwise estimate. -/
noncomputable def uvVertexDiameter {n : ℕ} (z : Fin (n + 1) → X) : ℝ :=
  (univ : Finset (Fin (n + 1) × Fin (n + 1))).sup' univ_nonempty
    (fun p => dist (z p.1) (z p.2))

omit [MeasurableSpace X] in
theorem uvVertexDiameter_nonneg {n : ℕ} (z : Fin (n + 1) → X) : 0 ≤ uvVertexDiameter z := by
  unfold uvVertexDiameter
  have h := le_sup' (fun p : Fin (n + 1) × Fin (n + 1) => dist (z p.1) (z p.2))
    (mem_univ (0, 0))
  simpa only [dist_self] using h

omit [MeasurableSpace X] in
theorem uvDistanceProduct_controls_diameter {n : ℕ} (T : UVKernelTree (X := X) n)
    (z : Fin (n + 1) → X) : 1 + uvVertexDiameter z ≤ T.distanceProduct z := by
  have h : uvVertexDiameter z ≤ T.distanceProduct z - 1 := by
    unfold uvVertexDiameter
    apply Finset.sup'_le
    intro p _
    linarith [uvDistanceProduct_controls_pair T z p.1 p.2]
  linarith

/-- Put the polynomial spatial weight onto each edge of the tree. -/
noncomputable def UVKernelTree.weighted (P : ℝ) : {n : ℕ} →
    UVKernelTree (X := X) n → UVKernelTree (X := X) n
  | 0, .root => .root
  | _ + 1, .attach T p W => .attach (T.weighted P) p
      (fun x y => ENNReal.ofReal ((1 + dist x y) ^ P) * W x y)

omit [MeasurableSpace X] in
theorem uvWeightedTree_integrand (P : ℝ) {n : ℕ} (T : UVKernelTree (X := X) n)
    (z : Fin (n + 1) → X) :
    (T.weighted P).integrand z = ENNReal.ofReal (T.distanceProduct z ^ P) * T.integrand z := by
  induction T with
  | root => simp [UVKernelTree.weighted, UVKernelTree.integrand, UVKernelTree.distanceProduct]
  | @attach n T p W ih =>
    simp only [UVKernelTree.weighted, UVKernelTree.integrand, UVKernelTree.distanceProduct, ih]
    have h : 0 ≤ T.distanceProduct (Fin.init z) := zero_le_one.trans (uvDistanceProduct_ge_one T _)
    rw [Real.mul_rpow h (by positivity), ENNReal.ofReal_mul (Real.rpow_nonneg h _)]
    ac_rfl

/-- The actual weighted tree integral underlying `lo:detail-tree-integral`.
    Only the one-edge weighted masses and measurability enter the estimate. -/
theorem uvWeightedTree_diameter_integral {P : ℝ} (hP : 0 ≤ P) {n : ℕ}
    (T : UVKernelTree (X := X) n) {C : ℝ≥0}
    (hC : UVKernelTree.Bounds μ (T.weighted P) C) (x : X) :
    uvIteratedIntegral μ n
      (fun z => ENNReal.ofReal ((1 + uvVertexDiameter z) ^ P) * T.integrand z) x ≤ (C : ℝ≥0∞) := by
  apply le_trans _ (uvKernelTree_integral_le μ hC x)
  apply uvIteratedIntegral_mono
  intro z
  rw [uvWeightedTree_integrand]
  apply mul_le_mul_right' _ _
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by linarith [uvVertexDiameter_nonneg z])
    (uvDistanceProduct_controls_diameter T z) hP)

end TreeIntegration

section HaarEdges

variable {X : Type*} [PseudoMetricSpace X] [AddCommGroup X] [IsTopologicalAddGroup X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [μ.IsAddLeftInvariant] [μ.IsNegInvariant]

/-- The edge mass condition used by the UV tree lemma follows from the
    weighted integral of the single difference kernel and Haar invariance. -/
theorem uvHaar_edge_weight_mass (P : ℝ) (J : X → ℝ≥0∞)
    (hDist : ∀ x y : X, dist x y = dist (x - y) 0) (x : X) :
    (∫⁻ y, ENNReal.ofReal ((1 + dist x y) ^ P) * J (x - y) ∂μ) =
      ∫⁻ y, ENNReal.ofReal ((1 + dist y 0) ^ P) * J y ∂μ := by
  calc
    _ = ∫⁻ y, ENNReal.ofReal ((1 + dist (x - y) 0) ^ P) * J (x - y) ∂μ := by
      apply lintegral_congr
      intro y
      rw [hDist x y]
    _ = _ := lintegral_sub_left_eq_self (fun y => ENNReal.ofReal ((1 + dist y 0) ^ P) * J y) x

end HaarEdges

section ConnectedEdges

variable {V : Type*} [DecidableEq V]

/-- Reachability by the undirected covariance edges between the ordered
    chains. An edge is stored with its original pair of endpoints. -/
inductive UVReach (edges : Finset (V × V)) (root : V) : V → Prop
  | root : UVReach edges root root
  | step {a b : V} {e : V × V} : UVReach edges root a → e ∈ edges →
      (e = (a, b) ∨ e = (b, a)) → UVReach edges root b

/-- The retained covariance edges, selected by adjoining a previously
    unvisited chain across a single edge at every step. -/
inductive UVSpanningGrowth (edges : Finset (V × V)) (root : V) :
    Finset V → Finset (V × V) → Prop
  | root : UVSpanningGrowth edges root {root} ∅
  | attach {S : Finset V} {T : Finset (V × V)} {a b : V} {e : V × V} :
      UVSpanningGrowth edges root S T → a ∈ S → b ∉ S → e ∈ edges →
      (e = (a, b) ∨ e = (b, a)) → UVSpanningGrowth edges root (insert b S) (insert e T)

theorem uvGrowth_root_mem {edges : Finset (V × V)} {root : V} {S : Finset V}
    {T : Finset (V × V)} (h : UVSpanningGrowth edges root S T) : root ∈ S := by
  induction h with
  | root => simp
  | attach _ _ _ _ _ ih => exact mem_insert_of_mem ih

theorem uvGrowth_invariants {edges : Finset (V × V)} {root : V} {S : Finset V}
    {T : Finset (V × V)} (h : UVSpanningGrowth edges root S T) :
    T ⊆ edges ∧ (∀ e ∈ T, e.1 ∈ S ∧ e.2 ∈ S) ∧ T.card + 1 = S.card := by
  induction h with
  | root => simp
  | @attach S T a b e _ ha hb he hor ih =>
    obtain ⟨hSub, hEnds, hCard⟩ := ih
    have hNew : e ∉ T := by
      intro heT
      obtain ⟨hLeft, hRight⟩ := hEnds e heT
      rcases hor with rfl | rfl
      · exact hb hRight
      · exact hb hLeft
    refine ⟨insert_subset he hSub, ?_, ?_⟩
    · intro f hf
      rcases mem_insert.mp hf with rfl | hf
      · rcases hor with rfl | rfl <;> simp [ha]
      · exact ⟨mem_insert_of_mem (hEnds f hf).1, mem_insert_of_mem (hEnds f hf).2⟩
    · rw [card_insert_of_not_mem hNew, card_insert_of_not_mem hb, hCard]

theorem uvReach_crosses {edges : Finset (V × V)} {root b : V} {S : Finset V}
    (h : UVReach edges root b) (hRoot : root ∈ S) (hB : b ∉ S) :
    ∃ a b e, a ∈ S ∧ b ∉ S ∧ e ∈ edges ∧ (e = (a, b) ∨ e = (b, a)) := by
  induction h with
  | root => exact (hB hRoot).elim
  | @step a b e _ he hor ih =>
    by_cases ha : a ∈ S
    · exact ⟨a, b, e, ha, hB, he, hor⟩
    · exact ih ha

/-- Keeping a cross-component edge at each step selects exactly `k-1`
    edges on the `k` chains of a connected pairing. -/
theorem uvConnected_spanningGrowth [Fintype V] {edges : Finset (V × V)} {root : V}
    (hConn : ∀ b, UVReach edges root b) :
    ∃ T, UVSpanningGrowth edges root univ T ∧ T ⊆ edges ∧ T.card + 1 = Fintype.card V := by
  have hComplete (n : ℕ) : ∀ (S : Finset V) (T : Finset (V × V)),
      Fintype.card V - S.card = n → UVSpanningGrowth edges root S T →
      ∃ U, UVSpanningGrowth edges root univ U := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro S T hn hG
      by_cases hS : S = univ
      · exact ⟨T, hS ▸ hG⟩
      have hMissing : ∃ b : V, b ∉ S := by
        by_contra! hall
        exact hS (eq_univ_of_forall hall)
      obtain ⟨b, hb⟩ := hMissing
      obtain ⟨a, c, e, ha, hc, he, hor⟩ := uvReach_crosses (hConn b) (uvGrowth_root_mem hG) hb
      have hNew := UVSpanningGrowth.attach hG ha hc he hor
      have hCard := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ S, hS⟩)
      rw [card_univ] at hCard
      apply ih (Fintype.card V - (insert c S).card) _ _ _ rfl hNew
      rw [card_insert_of_not_mem hc]
      omega
  obtain ⟨T, hT⟩ := hComplete _ {root} ∅ rfl (UVSpanningGrowth.root (edges := edges) (root := root))
  obtain ⟨hSub, _, hCard⟩ := uvGrowth_invariants hT
  exact ⟨T, hT, hSub, by simpa using hCard⟩

/-- Each selected covariance edge consumes two Gaussian insertions. The
    bound applies even when distinct pairs project to the same chain edge. -/
theorem uvConnected_insertions_degree {k pairs b d M : ℕ} (root : Fin k)
    (edge : Fin pairs → Fin k × Fin k)
    (hConn : ∀ i, UVReach (univ.image edge) root i)
    (hGaussian : 2 * pairs ≤ b) (hCutoff : b + 2 * d ≤ M) :
    2 * k - 2 ≤ b ∧ 2 * k - 2 ≤ M := by
  obtain ⟨T, _, hSub, hCard⟩ := uvConnected_spanningGrowth hConn
  have hCard' : T.card + 1 = k := by simpa using hCard
  have hT := card_le_card hSub
  have hImage : (univ.image edge).card ≤ pairs := by simpa using card_image_le (s := univ) (f := edge)
  omega

end ConnectedEdges

section WickCancellation

/-- Histories of putting `n+1` distinguished components into `p+1`
    nonempty blocks. Label blocks by the order of their first component.
    At each insertion the last component either creates a singleton new
    block or chooses one of the previously created blocks. -/
def uvPartitionHistory : ℕ → ℕ → Type
  | 0, 0 => PUnit
  | 0, _ + 1 => Empty
  | n + 1, 0 => uvPartitionHistory n 0
  | n + 1, p + 1 => uvPartitionHistory n p ⊕ (Fin (p + 2) × uvPartitionHistory n (p + 1))

instance uvPartitionHistoryFintype (n p : ℕ) : Fintype (uvPartitionHistory n p) := by
  induction n generalizing p with
  | zero => cases p <;> unfold uvPartitionHistory <;> infer_instance
  | succ n ih =>
    cases p with
    | zero => exact ih 0
    | succ p =>
      haveI := ih p
      haveI := ih (p + 1)
      unfold uvPartitionHistory
      infer_instance

/-- Count of partitions in the canonical component insertion order. -/
def uvPartitionCount (n p : ℕ) : ℕ := Fintype.card (uvPartitionHistory n p)

theorem uvPartitionCount_zero (p : ℕ) : uvPartitionCount 0 p = if p = 0 then 1 else 0 := by
  cases p <;> simp [uvPartitionCount, uvPartitionHistoryFintype, uvPartitionHistory]

theorem uvPartitionCount_succ (n p : ℕ) :
    uvPartitionCount (n + 1) p = (p + 1) * uvPartitionCount n p +
      (if p = 0 then 0 else uvPartitionCount n (p - 1)) := by
  cases p with
  | zero => change uvPartitionCount n 0 = (0 + 1) * uvPartitionCount n 0 + 0; simp
  | succ p =>
    change Fintype.card (uvPartitionHistory n p ⊕ (Fin (p + 2) × uvPartitionHistory n (p + 1))) = _
    simp [Fintype.card_sum, Fintype.card_prod, uvPartitionCount, Nat.add_comm]
    omega

theorem uvPartitionCount_above_support {n p : ℕ} (h : n < p) : uvPartitionCount n p = 0 := by
  induction n generalizing p with
  | zero => simp [uvPartitionCount_zero, (show p ≠ 0 by omega)]
  | succ n ih =>
    rw [uvPartitionCount_succ, ih (by omega : n < p),
      if_neg (by omega : p ≠ 0), ih (by omega : n < p - 1)]
    simp

/-- In the partition formula, a compatible coarsening with `p+1` blocks
    has the signed factorial weight `(-1)^p p!`. -/
def uvPartitionWeight (p : ℕ) : ℤ := (-1 : ℤ) ^ p * (p.factorial : ℤ)

/-- A fixed Wick pairing with `n+1` connected components contributes this
    total coefficient after summing partitions of its components. -/
def uvWickCoefficient (n : ℕ) : ℤ :=
  ∑ p ∈ range (n + 1), uvPartitionWeight p * (uvPartitionCount n p : ℤ)

theorem uvPartitionWeight_succ (p : ℕ) :
    uvPartitionWeight (p + 1) = -(uvPartitionWeight p * ((p : ℤ) + 1)) := by
  unfold uvPartitionWeight
  rw [pow_succ, Nat.factorial_succ]
  push_cast
  ring

/-- All disconnected pairings cancel in the cumulant coefficient. The
    zero-index case is the single connected component and retains weight one. -/
theorem uvWickCoefficient_connected (n : ℕ) : uvWickCoefficient n = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp [uvWickCoefficient, uvPartitionCount_zero, uvPartitionWeight]
  | succ n =>
    simp only [uvWickCoefficient, Nat.succ_ne_zero, if_false]
    have hRewrite (p : ℕ) :
        uvPartitionWeight p * (uvPartitionCount (n + 1) p : ℤ) =
        uvPartitionWeight p * ((p : ℤ) + 1) * (uvPartitionCount n p : ℤ) +
        uvPartitionWeight p * (if p = 0 then 0 else (uvPartitionCount n (p - 1) : ℤ)) := by
      rw [uvPartitionCount_succ]
      split <;> push_cast <;> ring
    simp_rw [hRewrite, sum_add_distrib]
    rw [sum_range_succ (f := fun p =>
        uvPartitionWeight p * ((p : ℤ) + 1) * (uvPartitionCount n p : ℤ))]
    rw [uvPartitionCount_above_support (Nat.lt_succ_self n)]
    simp only [Nat.cast_zero, mul_zero, add_zero]
    rw [sum_range_succ' (f := fun p =>
        uvPartitionWeight p * (if p = 0 then 0 else (uvPartitionCount n (p - 1) : ℤ)))]
    simp only [Nat.succ_ne_zero, if_false, if_true, Nat.add_sub_cancel, mul_zero, add_zero,
      uvPartitionWeight_succ, neg_mul, sum_neg_distrib, add_neg_cancel]

end WickCancellation

section UltravioletSums

/-- Choices of partners in a Wick pairing, starting each time from the
    first remaining vertex. A pairing of `2*j` vertices has `j` such choices. -/
def uvPairingHistory : ℕ → Type
  | 0 => PUnit
  | j + 1 => Fin (2 * j + 1) × uvPairingHistory j

instance uvPairingHistoryFintype (j : ℕ) : Fintype (uvPairingHistory j) := by
  induction j with
  | zero => unfold uvPairingHistory; infer_instance
  | succ j ih =>
    letI := ih
    unfold uvPairingHistory
    infer_instance

def uvPairingCount (j : ℕ) : ℕ := Fintype.card (uvPairingHistory j)

@[simp] theorem uvPairingCount_zero : uvPairingCount 0 = 1 := by
  simp [uvPairingCount, uvPairingHistoryFintype, uvPairingHistory]

theorem uvPairingCount_succ (j : ℕ) :
    uvPairingCount (j + 1) = (2 * j + 1) * uvPairingCount j := by
  change Fintype.card (Fin (2 * j + 1) × uvPairingHistory j) = _
  simp [Fintype.card_prod, uvPairingCount]

/-- The odd double factorial bound used to retain factorial dependence
    on the cumulant order. -/
theorem uvPairingCount_factorial (j : ℕ) : uvPairingCount j ≤ 2 ^ j * j.factorial := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [uvPairingCount_succ, Nat.factorial_succ, pow_succ]
    calc
      _ ≤ (2 * (j + 1)) * (2 ^ j * j.factorial) :=
        Nat.mul_le_mul (by omega) ih
      _ = _ := by ring

/-- The contribution of `2*j` Gaussian vertices with their Wick counts. -/
noncomputable def uvGaussianMajorant (C h : ℝ) (j : ℕ) : ℝ :=
  (uvPairingCount j : ℝ) * (C ^ 2 * h) ^ j

theorem uvGaussianMajorant_nonneg (C : ℝ) {h : ℝ} (hh : 0 ≤ h) (j : ℕ) :
    0 ≤ uvGaussianMajorant C h j := by unfold uvGaussianMajorant; positivity

theorem uvGaussianMajorant_succ (C h : ℝ) (j : ℕ) :
    uvGaussianMajorant C h (j + 1) = (C ^ 2 * ((2 * j + 1 : ℕ) : ℝ) * h) *
      uvGaussianMajorant C h j := by
  unfold uvGaussianMajorant
  rw [uvPairingCount_succ, pow_succ]
  push_cast
  ring

/-- Direct finite one-half-ratio tail estimate, including the first term. -/
theorem uvFiniteTail_two_head (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i) (j N : ℕ)
    (hRatio : ∀ i, j ≤ i → i < j + N → a (i + 1) ≤ a i / 2) :
    (∑ i ∈ range (N + 1), a (j + i)) ≤ 2 * a j := by
  induction N generalizing j with
  | zero => simp; linarith [ha j]
  | succ N ih =>
    rw [sum_range_succ']
    have hTail := ih (j + 1) (fun i hi hj => hRatio i (by omega) (by omega))
    have hHead := hRatio j le_rfl (by omega)
    simp only [← Nat.add_assoc] at hTail
    simp only [Nat.add_zero]
    have hEq : (∑ i ∈ range (N + 1), a (j + (i + 1))) =
        ∑ i ∈ range (N + 1), a (j + 1 + i) := by
      apply sum_congr rfl
      intro i _
      congr 1
      omega
    rw [hEq]
    linarith

/-- Geometric decay at finite degree cutoff follows from the actual
    double-factorial ratio. -/
theorem uvGaussianTail {C h : ℝ} {M j N : ℕ} (hh : 0 ≤ h)
    (hsmall : C ^ 2 * ((M : ℝ) + 1) * h ≤ 1 / 2)
    (hcut : 2 * (j + N) ≤ M) :
    (∑ i ∈ range (N + 1), uvGaussianMajorant C h (j + i)) ≤
      2 * uvGaussianMajorant C h j := by
  apply uvFiniteTail_two_head _ (uvGaussianMajorant_nonneg C hh)
  intro i _ hi
  have hIdx : 2 * i + 1 ≤ M + 1 := by omega
  have hIdx' : ((2 * i + 1 : ℕ) : ℝ) ≤ (M : ℝ) + 1 := by exact_mod_cast hIdx
  have hR : C ^ 2 * ((2 * i + 1 : ℕ) : ℝ) * h ≤ 1 / 2 := by
    calc
      _ ≤ C ^ 2 * ((M : ℝ) + 1) * h :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hIdx' (sq_nonneg _)) hh
      _ ≤ _ := hsmall
  rw [uvGaussianMajorant_succ]
  calc
    _ ≤ (1 / 2) * uvGaussianMajorant C h i :=
      mul_le_mul_of_nonneg_right hR (uvGaussianMajorant_nonneg C hh i)
    _ = _ := by ring

/-- Deterministic potential insertions can be summed geometrically starting
    from any prescribed first degree. -/
theorem uvDeterministicTail {r : ℝ} (hr : 0 ≤ r) (hsmall : r ≤ 1 / 2) (j N : ℕ) :
    (∑ i ∈ range (N + 1), r ^ (j + i)) ≤ 2 * r ^ j := by
  apply uvFiniteTail_two_head _ (fun i => pow_nonneg hr i)
  intro i _ _
  rw [pow_succ]
  calc
    _ ≤ r ^ i * (1 / 2) := mul_le_mul_of_nonneg_left hsmall (pow_nonneg hr i)
    _ = _ := by ring

/-- Exponential factor for choosing cuts between insertions and then
    choosing which of the insertions are Gaussian. -/
theorem uvChoiceCount_le (n gaussian k : ℕ) :
    (n - 1).choose (k - 1) * n.choose gaussian ≤ 4 ^ n := by
  have h (a b : ℕ) : a.choose b ≤ 2 ^ a := by
    cases a with
    | zero => cases b <;> simp [Nat.choose_zero_succ]
    | succ a => exact (Nat.choose_le_two_pow _ _ (by omega)).le
  calc
    _ ≤ 2 ^ (n - 1) * 2 ^ n := Nat.mul_le_mul (h _ _) (h _ _)
    _ ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)) le_rfl
    _ = _ := by rw [← mul_pow]; norm_num

/-- Bound on the complete fixed-count class after the individual graph
    integrals are bounded geometrically. The deterministic norm `q` enters
    once per deterministic vertex. -/
noncomputable def uvDiagramMajorant (C h q : ℝ) (k j d : ℕ) : ℝ :=
  C ^ (k + 1) * uvGaussianMajorant C h j * (C * q) ^ d

/-- Diagram labels at fixed insertion counts, given by cuts between
    chains, the Gaussian positions and the ordered partner choices. -/
abbrev UVDiagramIndex (n k j : ℕ) :=
  ↥((univ : Finset (Fin (n - 1))).powersetCard (k - 1)) ×
    ↥((univ : Finset (Fin n)).powersetCard (2 * j)) × uvPairingHistory j

theorem uvDiagramIndex_card (n k j : ℕ) :
    Fintype.card (UVDiagramIndex n k j) =
      ((n - 1).choose (k - 1)) * (n.choose (2 * j)) * uvPairingCount j := by
  simp [UVDiagramIndex, Fintype.card_prod, Fintype.card_coe, Finset.card_powersetCard,
    uvPairingCount, Nat.mul_assoc]

/-- The retained edge masses and unused covariance suprema require
    `n+k+j` kernel bounds. This theorem absorbs the choices of cuts and
    Gaussian positions into the spatial constant as in `lo:uv-graph-bound`. -/
theorem uvDiagramClass_bound {B h q : ℝ} (hB : 1 ≤ B) (hh : 0 ≤ h) (hq : 0 ≤ q)
    {k j d : ℕ} (diagrams : Finset (UVDiagramIndex (2 * j + d) k j))
    (weight : UVDiagramIndex (2 * j + d) k j → ℝ)
    (hWeight : ∀ i ∈ diagrams, weight i ≤ B ^ ((2 * j + d) + k + j) * h ^ j * q ^ d) :
    (∑ i ∈ diagrams, weight i) ≤ uvDiagramMajorant (4 * B ^ 2) h q k j d := by
  let n := 2 * j + d
  let C := 4 * B ^ 2
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have hCards : (diagrams.card : ℝ) ≤ 4 ^ n * (uvPairingCount j : ℝ) := by
    exact_mod_cast (Finset.card_le_univ diagrams).trans
      ((uvDiagramIndex_card n k j).le.trans
        (Nat.mul_le_mul_right _ (uvChoiceCount_le n (2 * j) k)))
  have hExp : n + k + j ≤ 2 * (n + k + 1) := by dsimp [n]; omega
  have hAbsorb : (4 : ℝ) ^ n * B ^ (n + k + j) ≤ C ^ (n + k + 1) := by
    calc
      _ ≤ 4 ^ (n + k + 1) * (B ^ 2) ^ (n + k + 1) := by
        apply mul_le_mul
        · exact pow_le_pow_right₀ (by norm_num) (by omega)
        · rw [← pow_mul]
          exact pow_le_pow_right₀ hB hExp
        · positivity
        · positivity
      _ = _ := by dsimp [C]; rw [mul_pow]
  calc
    _ ≤ ∑ _ ∈ diagrams, B ^ (n + k + j) * h ^ j * q ^ d := sum_le_sum hWeight
    _ = (diagrams.card : ℝ) * (B ^ (n + k + j) * h ^ j * q ^ d) := by simp
    _ ≤ (4 ^ n * (uvPairingCount j : ℝ)) * (B ^ (n + k + j) * h ^ j * q ^ d) :=
      mul_le_mul_of_nonneg_right hCards (by positivity)
    _ = (4 ^ n * B ^ (n + k + j)) * ((uvPairingCount j : ℝ) * h ^ j * q ^ d) := by ring
    _ ≤ C ^ (n + k + 1) * ((uvPairingCount j : ℝ) * h ^ j * q ^ d) :=
      mul_le_mul_of_nonneg_right hAbsorb (by positivity)
    _ = _ := by
      unfold uvDiagramMajorant uvGaussianMajorant
      change C ^ (n + k + 1) * _ = C ^ (k + 1) * _ * (C * q) ^ d
      have hN : n + k + 1 = k + 1 + (2 * j) + d := by dsimp [n]; omega
      rw [hN]
      simp only [pow_add, pow_mul C 2 j, mul_pow]
      ring

theorem uvDiagramMajorant_rectangle {C h q : ℝ} {M k j d N E : ℕ} (hC : 0 ≤ C)
    (hh : 0 ≤ h) (hq : 0 ≤ q)
    (hGaussian : C ^ 2 * ((M : ℝ) + 1) * h ≤ 1 / 2) (hBare : C * q ≤ 1 / 2)
    (hcut : 2 * (j + N) ≤ M) :
    (∑ i ∈ range (N + 1), ∑ e ∈ range (E + 1), uvDiagramMajorant C h q k (j + i) (d + e)) ≤
      4 * C ^ (k + 1) * uvGaussianMajorant C h j * (C * q) ^ d := by
  have hG := uvGaussianTail hh hGaussian hcut
  have hD := uvDeterministicTail (mul_nonneg hC hq) hBare d E
  have hG₀ : 0 ≤ ∑ i ∈ range (N + 1), uvGaussianMajorant C h (j + i) :=
    sum_nonneg (fun _ _ => uvGaussianMajorant_nonneg C hh _)
  have hD₀ : 0 ≤ ∑ e ∈ range (E + 1), (C * q) ^ (d + e) :=
    sum_nonneg (fun _ _ => pow_nonneg (mul_nonneg hC hq) _)
  calc
    _ = C ^ (k + 1) * ((∑ i ∈ range (N + 1), uvGaussianMajorant C h (j + i)) *
        ∑ e ∈ range (E + 1), (C * q) ^ (d + e)) := by
      simp only [uvDiagramMajorant, ← mul_sum, ← sum_mul]
      ring
    _ ≤ C ^ (k + 1) * ((2 * uvGaussianMajorant C h j) * (2 * (C * q) ^ d)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hG hD hD₀ (hG₀.trans hG)) (pow_nonneg hC _)
    _ = _ := by ring

/-- The high-order ultraviolet bound `lo:uv-high` for the summed connected
    diagram envelope. The first Gaussian exponent is `k-1`, as proved in
    `uvConnected_insertions_degree`. -/
theorem uvHigher_entry_bound {C h q : ℝ} {M k N E : ℕ} (hC : 1 ≤ C)
    (hh : 0 ≤ h) (hq : 0 ≤ q) (hk : 2 ≤ k)
    (hGaussian : C ^ 2 * ((M : ℝ) + 1) * h ≤ 1 / 2) (hBare : C * q ≤ 1 / 2)
    (hcut : 2 * (k - 1 + N) ≤ M) :
    (∑ i ∈ range (N + 1), ∑ d ∈ range (E + 1), uvDiagramMajorant C h q k (k - 1 + i) d) ≤
      (8 * C ^ 4) ^ k * (k.factorial : ℝ) * h ^ (k - 1) := by
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have hPC : (uvPairingCount (k - 1) : ℝ) ≤ 2 ^ (k - 1) * ((k - 1).factorial : ℝ) := by
    exact_mod_cast uvPairingCount_factorial (k - 1)
  have hFact : ((k - 1).factorial : ℝ) ≤ k.factorial := by
    exact_mod_cast Nat.factorial_le (Nat.sub_le k 1)
  have h₂ : (2 : ℝ) ^ (k - 1) ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
  have h₄ : (4 : ℝ) ≤ 4 ^ k := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (by omega : 1 ≤ k)
  have hC₁ : C ^ (k + 1) ≤ (C ^ 2) ^ k := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hC (by omega)
  have hC₂ : (C ^ 2) ^ (k - 1) ≤ (C ^ 2) ^ k :=
    pow_le_pow_right₀ (one_le_pow₀ hC) (Nat.sub_le _ _)
  calc
    _ ≤ 4 * C ^ (k + 1) * uvGaussianMajorant C h (k - 1) := by
      simpa only [zero_add, pow_zero, mul_one] using
        uvDiagramMajorant_rectangle (d := 0) (k := k) (E := E) hC₀ hh hq hGaussian hBare hcut
    _ = 4 * (uvPairingCount (k - 1) : ℝ) * (C ^ (k + 1) * (C ^ 2) ^ (k - 1)) * h ^ (k - 1) := by
      rw [uvGaussianMajorant, mul_pow]
      ring
    _ ≤ (4 ^ k * 2 ^ k) * ((C ^ 2) ^ k * (C ^ 2) ^ k) * (k.factorial : ℝ) * h ^ (k - 1) := by
      have hCP : 0 ≤ (uvPairingCount (k - 1) : ℝ) := by positivity
      have hCount : (uvPairingCount (k - 1) : ℝ) ≤ 2 ^ k * (k.factorial : ℝ) :=
        hPC.trans (mul_le_mul h₂ hFact (by positivity) (by positivity))
      have hLeft : 4 * (uvPairingCount (k - 1) : ℝ) ≤ 4 ^ k * (2 ^ k * (k.factorial : ℝ)) :=
        mul_le_mul h₄ hCount hCP (by positivity)
      have hMiddle : C ^ (k + 1) * (C ^ 2) ^ (k - 1) ≤ (C ^ 2) ^ k * (C ^ 2) ^ k :=
        mul_le_mul hC₁ hC₂ (by positivity) (by positivity)
      calc
        _ ≤ (4 ^ k * (2 ^ k * (k.factorial : ℝ))) * ((C ^ 2) ^ k * (C ^ 2) ^ k) *
              h ^ (k - 1) := by gcongr
        _ = _ := by ring
    _ = _ := by
      have hEight : (4 : ℝ) ^ k * 2 ^ k = 8 ^ k := by rw [← mul_pow]; norm_num
      have hFourth : (C ^ 2) ^ k * (C ^ 2) ^ k = (C ^ 4) ^ k := by
        rw [← mul_pow]
        congr 1
        ring
      rw [hEight, hFourth, ← mul_pow]

@[simp] theorem uvGaussianMajorant_zero (C h : ℝ) : uvGaussianMajorant C h 0 = 1 := by
  simp [uvGaussianMajorant]

@[simp] theorem uvGaussianMajorant_one (C h : ℝ) : uvGaussianMajorant C h 1 = C ^ 2 * h := by
  simp [uvGaussianMajorant, uvPairingCount_succ]

/-- The remainder of the entry mean after isolating the single
    deterministic counterterm has two diagram classes. The Gaussian class
    starts at two noise insertions. The pure deterministic class starts at
    two bare insertions. -/
theorem uvMean_entry_bound {C h q : ℝ} {M N E F : ℕ} (hC : 0 ≤ C) (hh : 0 ≤ h) (hq : 0 ≤ q)
    (hGaussian : C ^ 2 * ((M : ℝ) + 1) * h ≤ 1 / 2) (hBare : C * q ≤ 1 / 2)
    (hcut : 2 * (1 + N) ≤ M) :
    (∑ i ∈ range (N + 1), ∑ d ∈ range (E + 1), uvDiagramMajorant C h q 1 (1 + i) d) +
        (∑ d ∈ range (F + 1), uvDiagramMajorant C h q 1 0 (2 + d)) ≤
      4 * C ^ 4 * (h + q ^ 2) := by
  have hG := uvDiagramMajorant_rectangle (k := 1) (j := 1) (d := 0) (E := E)
    hC hh hq hGaussian hBare hcut
  simp only [zero_add, pow_zero, mul_one, uvGaussianMajorant_one] at hG
  have hD := uvDeterministicTail (mul_nonneg hC hq) hBare 2 F
  have hD₁ : (∑ d ∈ range (F + 1), uvDiagramMajorant C h q 1 0 (2 + d)) ≤
      C ^ 2 * (2 * (C * q) ^ 2) := by
    simp only [uvDiagramMajorant, uvGaussianMajorant_zero, mul_one, ← mul_sum]
    exact mul_le_mul_of_nonneg_left hD (pow_nonneg hC _)
  calc
    _ ≤ 4 * C ^ 2 * (C ^ 2 * h) + C ^ 2 * (2 * (C * q) ^ 2) := add_le_add hG hD₁
    _ ≤ _ := by nlinarith only [mul_nonneg (pow_nonneg hC 4) (sq_nonneg q)]

/-- The bare bootstrap makes the deterministic mean remainder of order
    `h` with a constant independent of the bare bootstrap threshold. -/
theorem uvBare_square_le {A h q : ℝ} (hh : 0 ≤ h) (hq : 0 ≤ q)
    (hBare : q ≤ A * h) (hSmall : A ^ 2 * h ≤ 1) : q ^ 2 ≤ h := by
  calc
    _ ≤ (A * h) ^ 2 := pow_le_pow_left₀ hq hBare _
    _ = (A ^ 2 * h) * h := by ring
    _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hSmall hh

end UltravioletSums

section AnchoredProjection

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

/-- Weighted anchored profile norm on the relative-variable space. -/
noncomputable def uvWeightedL1 (w : X → ℝ) (F : X → ℂ) : ℝ :=
  ∫ z, w z * ‖F z‖ ∂μ

/-- Remove the zero mode using the smoothed unit diagonal. -/
noncomputable def uvMeanComplement (Q F : X → ℂ) : X → ℂ :=
  fun z => F z - (∫ x, F x ∂μ) * Q z

theorem uvMass_norm_le_weighted {w : X → ℝ} {F : X → ℂ}
    (hw : ∀ z, 1 ≤ w z) (hF : Integrable F μ) (hWF : Integrable (fun z => w z * ‖F z‖) μ) :
    ‖∫ z, F z ∂μ‖ ≤ uvWeightedL1 μ w F := by
  refine (norm_integral_le_integral_norm F).trans (integral_mono hF.norm hWF ?_)
  intro z
  exact le_mul_of_one_le_left (norm_nonneg _) (hw z)

theorem uvMeanComplement_zero_mass {Q F : X → ℂ}
    (hF : Integrable F μ) (hQ : Integrable Q μ) (hMass : (∫ z, Q z ∂μ) = 1) :
    (∫ z, uvMeanComplement μ Q F z ∂μ) = 0 := by
  let a := ∫ z, F z ∂μ
  have hAQ : Integrable (fun z => a * Q z) μ := hQ.const_mul a
  change (∫ z, F z - a * Q z ∂μ) = 0
  rw [integral_sub hF hAQ, integral_const_mul, hMass, mul_one, sub_self]

/-- Isolating a bare insertion along the unit diagonal leaves precisely the
    same complementary profile. -/
theorem uvMeanComplement_diagonal_shift {Q F : X → ℂ} (a : ℂ)
    (hF : Integrable F μ) (hQ : Integrable Q μ) (hMass : (∫ z, Q z ∂μ) = 1) :
    uvMeanComplement μ Q (fun z => F z + a * Q z) = uvMeanComplement μ Q F := by
  funext z
  unfold uvMeanComplement
  rw [integral_add hF (hQ.const_mul a), integral_const_mul, hMass, mul_one]
  ring

/-- The complementary projection is bounded in the weighted norm. The
    constant is `1 + ‖Q‖_{1,w}`, with the unit mass of the diagonal used
    separately for the zero-mode and shift identities. -/
theorem uvMeanComplement_weighted {w : X → ℝ} {Q F : X → ℂ}
    (hW : Measurable w) (hW₁ : ∀ z, 1 ≤ w z) (hF : Integrable F μ) (hQ : Integrable Q μ)
    (hWF : Integrable (fun z => w z * ‖F z‖) μ) (hWQ : Integrable (fun z => w z * ‖Q z‖) μ) :
    uvWeightedL1 μ w (uvMeanComplement μ Q F) ≤ (1 + uvWeightedL1 μ w Q) * uvWeightedL1 μ w F := by
  let a := ∫ z, F z ∂μ
  have hAQ : Integrable (fun z => a * Q z) μ := hQ.const_mul a
  have hDom (z : X) : w z * ‖F z - a * Q z‖ ≤ w z * ‖F z‖ + ‖a‖ * (w z * ‖Q z‖) := by
    have h := mul_le_mul_of_nonneg_left (norm_sub_le (F z) (a * Q z))
      (zero_le_one.trans (hW₁ z))
    rw [norm_mul, mul_add] at h
    calc
      _ ≤ w z * ‖F z‖ + w z * (‖a‖ * ‖Q z‖) := h
      _ = _ := by ring
  have hDomInt : Integrable (fun z => w z * ‖F z‖ + ‖a‖ * (w z * ‖Q z‖)) μ :=
    hWF.add (hWQ.const_mul _)
  have hComp : Integrable (fun z => w z * ‖F z - a * Q z‖) μ :=
    hDomInt.mono' (hW.aestronglyMeasurable.mul (hF.sub hAQ).aestronglyMeasurable.norm)
      (.of_forall fun z => by
        rw [Real.norm_of_nonneg (mul_nonneg (zero_le_one.trans (hW₁ z)) (norm_nonneg _))]
        exact hDom z)
  have hQ₀ : 0 ≤ uvWeightedL1 μ w Q := integral_nonneg (fun z =>
    mul_nonneg (zero_le_one.trans (hW₁ z)) (norm_nonneg _))
  calc
    _ ≤ ∫ z, w z * ‖F z‖ + ‖a‖ * (w z * ‖Q z‖) ∂μ := integral_mono hComp hDomInt hDom
    _ = uvWeightedL1 μ w F + ‖a‖ * uvWeightedL1 μ w Q := by
      unfold uvWeightedL1
      rw [integral_add hWF (hWQ.const_mul _), integral_const_mul]
    _ ≤ uvWeightedL1 μ w F + uvWeightedL1 μ w F * uvWeightedL1 μ w Q :=
      add_le_add_left (mul_le_mul_of_nonneg_right (uvMass_norm_le_weighted μ hW₁ hF hWF) hQ₀) _
    _ = _ := by ring

end AnchoredProjection

/-- The kernel dilation contributes `ε^(6k)` and removal of the common
    translation leaves exactly `2k-1` four-dimensional integrations. -/
theorem uvAnchor_dilation_exponent {ε : ℝ} (hε : ε ≠ 0) (k : ℕ) :
    ε ^ (6 * k) * ε ^ (-(4 * (2 * (k : ℤ) - 1))) = ε ^ (4 - 2 * (k : ℤ)) := by
  rw [← zpow_natCast ε (6 * k), ← zpow_add₀ hε]
  congr 1
  push_cast
  ring

section PotentialWords

variable {R : Type*} [Ring R]

/-- Choose between the Gaussian and deterministic potential insertions. -/
def uvChoosePotential (A B : R) : Bool → R
  | false => A
  | true => B

/-- The operator product for one ordered assignment of potential types.
    The number `j` counts propagators, so the word has `j+1` insertions. -/
def uvPotentialWord (A B K : R) : (j : ℕ) → (Fin (j + 1) → Bool) → R
  | 0, w => uvChoosePotential A B (w 0)
  | j + 1, w => uvChoosePotential A B (w 0) * K * uvPotentialWord A B K j (Fin.tail w)

/-- Exact expansion of each finite operator chain into Gaussian and bare
    insertion words, with the original operator order retained. -/
theorem uvPotentialWord_sum (A B K : R) (j : ℕ) :
    (∑ w : Fin (j + 1) → Bool, uvPotentialWord A B K j w) = ((A + B) * K) ^ j * (A + B) := by
  induction j with
  | zero =>
    let e : Bool ≃ (Fin 1 → Bool) :=
      { toFun := fun b _ => b
        invFun := fun f => f 0
        left_inv := fun _ => rfl
        right_inv := fun f => funext (fun i => congrArg f
          (Fin.ext (by have hi := i.isLt; omega : (0 : Fin 1).val = i.val))) }
    rw [← Fintype.sum_equiv e (fun b => uvChoosePotential A B b) _ (fun _ => rfl)]
    simp [Fintype.sum_bool, uvChoosePotential, add_comm]
  | succ j ih =>
    let e : Bool × (Fin (j + 1) → Bool) ≃ (Fin (j + 2) → Bool) :=
      Fin.consEquiv (fun _ => Bool)
    have h := Fintype.sum_equiv e
      (fun p : Bool × (Fin (j + 1) → Bool) => uvChoosePotential A B p.1 * K * uvPotentialWord A B K j p.2)
      (uvPotentialWord A B K (j + 1)) (fun p => by simp [e, uvPotentialWord, Fin.consEquiv])
    rw [← h, Fintype.sum_prod_type]
    simp_rw [← mul_sum, ih]
    rw [Fintype.sum_bool, pow_succ']
    simp only [uvChoosePotential]
    noncomm_ring

theorem uvFiniteVertex_words (A B K : R) (M : ℕ) :
    finiteVertex (M + 1) (A + B) K = ∑ j ∈ range (M + 1),
      ∑ w : Fin (j + 1) → Bool, uvPotentialWord A B K j w := by
  rw [finiteVertex_eq_sum]
  simp_rw [uvPotentialWord_sum]

/-- Number of deterministic vertices in a fixed ordered word. -/
def uvBareVertexCount : (j : ℕ) → (Fin (j + 1) → Bool) → ℕ
  | 0, w => if w 0 then 1 else 0
  | j + 1, w => (if w 0 then 1 else 0) + uvBareVertexCount j (Fin.tail w)

open Polynomial in
/-- The Gaussian positions each contribute at least one degree and the
    deterministic positions at least two. This degree bound holds for the
    actual noncommutative operator word. -/
theorem uvPotentialWord_vanishesBelow {A B K : R[X]}
    (hA : VanishesBelow 1 A) (hB : VanishesBelow 2 B) (j : ℕ) (w : Fin (j + 1) → Bool) :
    VanishesBelow (j + 1 + uvBareVertexCount j w) (uvPotentialWord A B K j w) := by
  have hK : VanishesBelow 0 K := by simp [VanishesBelow]
  have hFirst (b : Bool) : VanishesBelow (1 + if b then 1 else 0) (uvChoosePotential A B b) := by
    cases b
    · exact hA
    · exact hB
  induction j with
  | zero => exact hFirst (w 0)
  | succ j ih =>
    rw [uvPotentialWord, uvBareVertexCount]
    simpa only [add_zero, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
      ((hFirst (w 0)).mul hK).mul (ih (Fin.tail w))

open Polynomial in
/-- Projection onto a degree applies the corresponding insertion-count
    restriction directly to the expanded vertex. -/
theorem uvFiniteVertex_coeff_words_bounded {A B K : R[X]}
    (hA : VanishesBelow 1 A) (hB : VanishesBelow 2 B) (n M : ℕ) :
    (finiteVertex (M + 1) (A + B) K).coeff n = ∑ j ∈ range (M + 1),
      ∑ w : Fin (j + 1) → Bool,
        if j + 1 + uvBareVertexCount j w ≤ n then (uvPotentialWord A B K j w).coeff n else 0 := by
  rw [uvFiniteVertex_words]
  simp_rw [Polynomial.finset_sum_coeff]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro w _
  split
  · rfl
  · exact uvPotentialWord_vanishesBelow hA hB j w n (by omega)

end PotentialWords

section ContinuousPath

open scoped ContinuousMap

variable {X : Type*} [TopologicalSpace X] [FirstCountableTopology X] [CompactSpace X]
  [AddCommGroup X] [IsTopologicalAddGroup X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X)

omit [FirstCountableTopology X] in
theorem uvConvolution_slice_integrable {K : X → ℂ} (hK : Integrable K μ) (f : C(X, ℂ)) (x : X) :
    Integrable (fun y => K y * f (x - y)) μ := by
  apply (hK.norm.mul_const ‖f‖).mono'
  · exact hK.aestronglyMeasurable.mul (f.continuous.comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable
  · exact .of_forall fun y => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm (x - y)) (norm_nonneg _)

/-- Convolution with the rescaled Green segment or the smoothing heat
    kernel as an operator on continuous profiles. Its kernel need only be
    integrable. In particular the Green kernel may be singular at zero. -/
noncomputable def uvConvolution (K : X → ℂ) (hK : Integrable K μ) : Module.End ℂ C(X, ℂ) where
  toFun f :=
    { toFun := fun x => ∫ y, K y * f (x - y) ∂μ
      continuous_toFun := by
        apply MeasureTheory.continuous_of_dominated (bound := fun y => ‖K y‖ * ‖f‖)
        · exact fun x => (uvConvolution_slice_integrable μ hK f x).aestronglyMeasurable
        · intro x
          exact .of_forall fun y => by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm (x - y)) (norm_nonneg _)
        · exact hK.norm.mul_const ‖f‖
        · exact .of_forall fun y => continuous_const.mul (f.continuous.comp
            (continuous_id.sub continuous_const)) }
  map_add' f g := by
    ext x
    change (∫ y, K y * (f (x - y) + g (x - y)) ∂μ) =
      (∫ y, K y * f (x - y) ∂μ) + ∫ y, K y * g (x - y) ∂μ
    simp only [mul_add]
    exact integral_add (uvConvolution_slice_integrable μ hK f x) (uvConvolution_slice_integrable μ hK g x)
  map_smul' c f := by
    ext x
    change (∫ y, K y * (c * f (x - y)) ∂μ) = c * ∫ y, K y * f (x - y) ∂μ
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact .of_forall fun _ => by ring

/-- On the torus the translated convolution has the anchored kernel
    representation `K(x-y)`, as used for every propagator edge. -/
theorem uvConvolution_kernel_form [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
    (K : X → ℂ) (hK : Integrable K μ) (f : C(X, ℂ)) (x : X) :
    (uvConvolution μ K hK f) x = ∫ y, K (x - y) * f y ∂μ := by
  change (∫ y, K y * f (x - y) ∂μ) = _
  simpa only [sub_sub_cancel] using
    integral_sub_left_eq_self (fun y => K (x - y) * f y) μ x

theorem uvConvolution_norm_le (K : X → ℂ) (hK : Integrable K μ) (f : C(X, ℂ)) :
    ‖uvConvolution μ K hK f‖ ≤ (∫ y, ‖K y‖ ∂μ) * ‖f‖ := by
  have hK₀ : 0 ≤ ∫ y, ‖K y‖ ∂μ := integral_nonneg (fun _ => norm_nonneg _)
  apply (ContinuousMap.norm_le _ (mul_nonneg hK₀ (norm_nonneg _))).mpr
  intro x
  change ‖∫ y, K y * f (x - y) ∂μ‖ ≤ (∫ y, ‖K y‖ ∂μ) * ‖f‖
  calc
    _ ≤ ∫ y, ‖K y * f (x - y)‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, ‖K y‖ * ‖f‖ ∂μ := by
      apply integral_mono (uvConvolution_slice_integrable μ hK f x).norm (hK.norm.mul_const _)
      intro y
      change ‖K y * f (x - y)‖ ≤ ‖K y‖ * ‖f‖
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (norm_nonneg _)
    _ = _ := integral_mul_const _ _

/-- A sample of the smooth rescaled noise and the bare counterterm are
    multiplication operators on the profile space. -/
def uvMultiplication (V : C(X, ℂ)) : Module.End ℂ C(X, ℂ) where
  toFun f := V * f
  map_add' f g := mul_add V f g
  map_smul' c f := by ext; simp [mul_comm, mul_left_comm]

/-- The physical chain produced by a potential word on a consecutive
    sequence of convolution variables, with a continuous right profile. -/
noncomputable def uvPathProfile (K : X → ℂ) (hK : Integrable K μ)
    (A B f : C(X, ℂ)) : (j : ℕ) → (Fin (j + 1) → Bool) → C(X, ℂ)
  | 0, w => (if w 0 then B else A) * f
  | j + 1, w => (if w 0 then B else A) *
      uvConvolution μ K hK (uvPathProfile K hK A B f j (Fin.tail w))

theorem uvPotentialWord_apply_path (K : X → ℂ) (hK : Integrable K μ)
    (A B f : C(X, ℂ)) (j : ℕ) (w : Fin (j + 1) → Bool) :
    uvPotentialWord (uvMultiplication A) (uvMultiplication B) (uvConvolution μ K hK) j w f =
      uvPathProfile μ K hK A B f j w := by
  induction j with
  | zero => cases h : w 0 <;> simp [uvPotentialWord, uvPathProfile, uvChoosePotential, uvMultiplication, h]
  | succ j ih =>
    rw [uvPotentialWord, uvPathProfile, Module.End.mul_apply, Module.End.mul_apply, ih]
    cases h : w 0 <;> simp [uvChoosePotential, uvMultiplication, h]

/-- A sample-wise bound for the actual path, with one factor of the
    potential norm per vertex and one Green `L¹` norm per propagator. -/
theorem uvPathProfile_norm_le (K : X → ℂ) (hK : Integrable K μ)
    (A B f : C(X, ℂ)) {S : ℝ} (hA : ‖A‖ ≤ S) (hB : ‖B‖ ≤ S)
    (j : ℕ) (w : Fin (j + 1) → Bool) :
    ‖uvPathProfile μ K hK A B f j w‖ ≤ S ^ (j + 1) * (∫ y, ‖K y‖ ∂μ) ^ j * ‖f‖ := by
  let k := ∫ y, ‖K y‖ ∂μ
  have hk : 0 ≤ k := integral_nonneg (fun _ => norm_nonneg _)
  have hS : 0 ≤ S := (norm_nonneg A).trans hA
  have hp (b : Bool) : ‖(if b then B else A)‖ ≤ S := by cases b <;> assumption
  induction j with
  | zero =>
    simp only [uvPathProfile, Nat.zero_add, pow_zero, pow_one, mul_one]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hp (w 0)) (norm_nonneg f))
  | succ j ih =>
    simp only [uvPathProfile]
    let tail := uvPathProfile μ K hK A B f j (Fin.tail w)
    calc
      _ ≤ ‖(if w 0 then B else A)‖ * ‖uvConvolution μ K hK tail‖ := norm_mul_le _ _
      _ ≤ S * (k * ‖tail‖) := mul_le_mul (hp _) (uvConvolution_norm_le μ K hK tail)
        (norm_nonneg _) hS
      _ ≤ S * (k * (S ^ (j + 1) * k ^ j * ‖f‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ih (Fin.tail w)) hk) hS
      _ = S ^ (j + 1 + 1) * k ^ (j + 1) * ‖f‖ := by rw [pow_succ S (j + 1), pow_succ k j]; ring

/-- Exterior heat smoothing of the finite Green-path vertex. Taking `f`
    to be the right heat kernel centred at the target endpoint gives the
    doubly smoothed finite kernel of the entry expansion. -/
theorem uvSmoothedVertex_path_expansion (K L : X → ℂ) (hK : Integrable K μ) (hL : Integrable L μ)
    (A B f : C(X, ℂ)) (M : ℕ) (x : X) :
    (uvConvolution μ L hL (finiteVertex (M + 1) (uvMultiplication A + uvMultiplication B)
      (uvConvolution μ K hK) f)) x =
    ∑ j ∈ range (M + 1), ∑ w : Fin (j + 1) → Bool,
      ∫ y, L y * (uvPathProfile μ K hK A B f j w) (x - y) ∂μ := by
  rw [uvFiniteVertex_words]
  simp only [LinearMap.sum_apply, map_sum, ContinuousMap.sum_apply, uvPotentialWord_apply_path]
  rfl

/-- Path labels keep the length and the assignment of Gaussian and bare
    insertions together. -/
abbrev UVWordIndex (M : ℕ) := Σ j : Fin (M + 1), Fin ((j : ℕ) + 1) → Bool

/-- A word's integral after inserting the left exterior heat factor. -/
noncomputable def uvSmoothedWord (K L : X → ℂ) (hK : Integrable K μ)
    (A B f : C(X, ℂ)) (x : X) {M : ℕ} (p : UVWordIndex M) : ℂ :=
  ∫ y, L y * (uvPathProfile μ K hK A B f p.1 p.2) (x - y) ∂μ

theorem uvSmoothedVertex_word_index (K L : X → ℂ) (hK : Integrable K μ) (hL : Integrable L μ)
    (A B f : C(X, ℂ)) (M : ℕ) (x : X) :
    (uvConvolution μ L hL (finiteVertex (M + 1) (uvMultiplication A + uvMultiplication B)
      (uvConvolution μ K hK) f)) x =
    ∑ p : UVWordIndex M, uvSmoothedWord μ K L hK A B f x p := by
  rw [uvSmoothedVertex_path_expansion, Fintype.sum_sigma]
  simpa only [uvSmoothedWord] using
    (Fin.sum_univ_eq_sum_range (fun j => ∑ w : Fin (j + 1) → Bool,
      ∫ y, L y * (uvPathProfile μ K hK A B f j w) (x - y) ∂μ) (M + 1)).symm

end ContinuousPath

section JointMoments

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] (P : Measure Ω)

/-- The product moment of finitely many path sums, expanded into one path
    per slot. The only analytic condition for this finite sum exchange is
    integrability of the individual path products. -/
theorem uvJointMoment_path_expansion {J : ι → Type*} [∀ i, Fintype (J i)]
    (F : ∀ i, J i → Ω → ℂ)
    (hF : ∀ p : ∀ i, J i, Integrable (fun ω => ∏ i, F i (p i) ω) P) :
    (∫ ω, ∏ i, (∑ p : J i, F i p ω) ∂P) =
      ∑ p : ∀ i, J i, ∫ ω, ∏ i, F i (p i) ω ∂P := by
  rw [← integral_finset_sum univ (fun _ _ => hF _)]
  apply integral_congr_ae
  exact .of_forall fun ω => Fintype.prod_sum (fun i p => F i p ω)

end JointMoments

section PhysicalMoments

open scoped ContinuousMap

variable {X Ω ι : Type*} [TopologicalSpace X] [FirstCountableTopology X] [CompactSpace X]
  [AddCommGroup X] [IsTopologicalAddGroup X] [MeasurableSpace X] [BorelSpace X]
  [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] (μ : Measure X) (P : Measure Ω)

/-- Joint moments of the concrete smoothed continuum vertices have one
    path per slot. The Green segments, exterior heat profiles, locations
    and cutoffs can be selected separately between slots. -/
theorem uvSmoothedVertex_joint_path_moment (K L : ι → X → ℂ)
    (hK : ∀ i, Integrable (K i) μ) (hL : ∀ i, Integrable (L i) μ)
    (A B : ι → Ω → C(X, ℂ)) (f : ι → C(X, ℂ)) (M : ι → ℕ) (x : ι → X)
    (hInt : ∀ p : ∀ i, UVWordIndex (M i), Integrable (fun ω => ∏ i,
      uvSmoothedWord μ (K i) (L i) (hK i) (A i ω) (B i ω) (f i) (x i) (p i)) P) :
    (∫ ω, ∏ i, (uvConvolution μ (L i) (hL i)
      (finiteVertex (M i + 1) (uvMultiplication (A i ω) + uvMultiplication (B i ω))
        (uvConvolution μ (K i) (hK i)) (f i))) (x i) ∂P) =
    ∑ p : ∀ i, UVWordIndex (M i), ∫ ω, ∏ i,
      uvSmoothedWord μ (K i) (L i) (hK i) (A i ω) (B i ω) (f i) (x i) (p i) ∂P := by
  simp_rw [uvSmoothedVertex_word_index]
  exact uvJointMoment_path_expansion P _ hInt

end PhysicalMoments

section GaussianArrays

/-- The unit Gaussian measure used for each independent real coordinate. -/
noncomputable def uvNormalMeasure : Measure ℝ := volume.withDensity (ENNReal.ofReal ∘ standardGaussianDensity)

private theorem uvNormalDensity_nonneg (x : ℝ) : 0 ≤ standardGaussianDensity x := by
  unfold standardGaussianDensity
  positivity

private theorem uvNormalDensity_measurable : Measurable (ENNReal.ofReal ∘ standardGaussianDensity) := by
  apply ENNReal.measurable_ofReal.comp
  exact (by unfold standardGaussianDensity; fun_prop : Continuous standardGaussianDensity).measurable

private theorem uvNormalDensity_integral : (∫ x, standardGaussianDensity x) = 1 := by
  simp only [standardGaussianDensity, integral_const_mul, integral_gaussian]
  have h : Real.pi / (1 / 2) = 2 * Real.pi := by ring
  rw [h, inv_mul_cancel₀ (by positivity)]

instance uvNormalMeasure_probability : IsProbabilityMeasure uvNormalMeasure := by
  constructor
  rw [uvNormalMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hInt : Integrable standardGaussianDensity := by
    simpa using integrable_polynomial_standardGaussian (1 : Polynomial ℝ)
  change (∫⁻ x, ENNReal.ofReal (standardGaussianDensity x)) = 1
  rw [← ofReal_integral_eq_lintegral_ofReal hInt (.of_forall uvNormalDensity_nonneg),
    uvNormalDensity_integral, ENNReal.ofReal_one]

theorem uvNormalIntegral_eq (f : ℝ → ℝ) :
    (∫ x, f x ∂uvNormalMeasure) = ∫ x, standardGaussianDensity x * f x := by
  rw [uvNormalMeasure, integral_withDensity_eq_integral_toReal_smul uvNormalDensity_measurable
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [Function.comp_apply, ENNReal.toReal_ofReal (uvNormalDensity_nonneg _), smul_eq_mul]

theorem uvNormal_monomial_integrable (n : ℕ) : Integrable (fun x : ℝ => x ^ n) uvNormalMeasure := by
  rw [uvNormalMeasure, integrable_withDensity_iff_integrable_smul' uvNormalDensity_measurable
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simpa only [Function.comp_apply, ENNReal.toReal_ofReal (uvNormalDensity_nonneg _), smul_eq_mul, mul_comm,
    Polynomial.eval_pow, Polynomial.eval_X] using
    integrable_polynomial_standardGaussian ((Polynomial.X : Polynomial ℝ) ^ n)

/-- Standard real Gaussian moments as integrals of powers. -/
noncomputable def uvNormalMoment (n : ℕ) : ℝ := ∫ x, x ^ n ∂uvNormalMeasure

@[simp] theorem uvNormalMoment_zero : uvNormalMoment 0 = 1 := by
  simp [uvNormalMoment]

/-- The one-dimensional Wick recurrence follows from the actual real
    Gaussian law by polynomial integration by parts. -/
theorem uvNormalMoment_succ (n : ℕ) : uvNormalMoment (n + 1) = (n : ℝ) * uvNormalMoment (n - 1) := by
  have hIbp := gaussianPolynomial_integrationByParts ((Polynomial.X : Polynomial ℝ) ^ n)
  simp only [Polynomial.eval_pow, Polynomial.eval_X] at hIbp
  calc
    _ = ∫ x, x * x ^ n * standardGaussianDensity x := by
      rw [uvNormalMoment, uvNormalIntegral_eq]
      apply integral_congr_ae
      exact .of_forall fun x => by dsimp only; rw [pow_succ]; ring
    _ = ∫ x, (((Polynomial.X : Polynomial ℝ) ^ n).derivative.eval x) * standardGaussianDensity x :=
      hIbp
    _ = _ := by
      rw [uvNormalMoment, uvNormalIntegral_eq, ← integral_const_mul]
      apply integral_congr_ae
      exact .of_forall fun x => by
        simp only [Polynomial.derivative_X_pow, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, smul_eq_mul]
        ring

theorem uvNormalMoment_odd (n : ℕ) : uvNormalMoment (2 * n + 1) = 0 := by
  induction n with
  | zero => rw [show 2 * 0 + 1 = 0 + 1 by rfl, uvNormalMoment_succ]; simp
  | succ n ih =>
    rw [uvNormalMoment_succ, show 2 * (n + 1) - 1 = 2 * n + 1 by omega, ih, mul_zero]

theorem uvNormalMoment_even (n : ℕ) : uvNormalMoment (2 * n) = (uvPairingCount n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, uvNormalMoment_succ, Nat.add_sub_cancel,
      ih, uvPairingCount_succ]
    push_cast
    ring

/-- The finite-dimensional independent standard Gaussian law. -/
noncomputable def uvGaussianArray {ι : Type*} [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi (fun _ => uvNormalMeasure)

theorem uvGaussianArray_powers_integrable {ι : Type*} [Fintype ι] (n : ι → ℕ) :
    Integrable (fun x : ι → ℝ => ∏ i, x i ^ n i) uvGaussianArray := by
  letI : MeasureSpace ℝ := ⟨uvNormalMeasure⟩
  letI : IsProbabilityMeasure (volume : Measure ℝ) := uvNormalMeasure_probability
  simpa only [volume_pi] using Integrable.fintype_prod (fun i => uvNormal_monomial_integrable (n i))

theorem uvGaussianArray_powers_integral {ι : Type*} [Fintype ι] (n : ι → ℕ) :
    (∫ x : ι → ℝ, (∏ i, x i ^ n i) ∂uvGaussianArray) = ∏ i, uvNormalMoment (n i) := by
  letI : MeasureSpace ℝ := ⟨uvNormalMeasure⟩
  letI : IsProbabilityMeasure (volume : Measure ℝ) := uvNormalMeasure_probability
  simpa only [volume_pi] using integral_fintype_prod_eq_prod ι (fun i (x : ℝ) => x ^ n i)

open MvPolynomial

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

omit [DecidableEq σ] in
theorem uvArray_eval_monomial (s : σ →₀ ℕ) (a : ℝ) (x : σ → ℝ) :
    MvPolynomial.eval x (monomial s a) = a * ∏ i, x i ^ s i := by
  rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype]
  exact fun _ => pow_zero _

omit [DecidableEq σ] in
/-- Every polynomial in a finite independent Gaussian array is genuinely
    integrable under its product law. -/
theorem uvGaussianArray_polynomial_integrable (p : MvPolynomial σ ℝ) :
    Integrable (fun x => MvPolynomial.eval x p) uvGaussianArray := by
  induction p using MvPolynomial.induction_on' with
  | monomial s a =>
    simpa only [uvArray_eval_monomial] using (uvGaussianArray_powers_integrable s).const_mul a
  | add p q hp hq => simpa only [map_add] using hp.add hq

/-- Expectation of a polynomial under the actual finite Gaussian law. -/
noncomputable def uvGaussianExpectation : MvPolynomial σ ℝ →ₗ[ℝ] ℝ where
  toFun p := ∫ x, MvPolynomial.eval x p ∂uvGaussianArray
  map_add' p q := by
    simp only [map_add]
    exact integral_add (uvGaussianArray_polynomial_integrable p) (uvGaussianArray_polynomial_integrable q)
  map_smul' a p := by
    simp only [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, integral_const_mul,
      RingHom.id_apply, smul_eq_mul]

omit [DecidableEq σ] in
theorem uvGaussianExpectation_monomial (s : σ →₀ ℕ) (a : ℝ) :
    uvGaussianExpectation (monomial s a) = a * ∏ i, uvNormalMoment (s i) := by
  change (∫ x, MvPolynomial.eval x (monomial s a) ∂uvGaussianArray) = _
  simp_rw [uvArray_eval_monomial, integral_const_mul, uvGaussianArray_powers_integral]

/-- Gaussian integration by parts in any coordinate, proved via the
    independent product law and the one-dimensional recurrence. -/
theorem uvGaussianExpectation_coordinate_IBP (i : σ) (p : MvPolynomial σ ℝ) :
    uvGaussianExpectation (MvPolynomial.X i * p) = uvGaussianExpectation (pderiv i p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial s a =>
    rw [MvPolynomial.X, MvPolynomial.monomial_mul, pderiv_monomial,
      uvGaussianExpectation_monomial, uvGaussianExpectation_monomial, one_mul]
    let m := (Finsupp.single i 1 : σ →₀ ℕ) + s
    let n := s - (Finsupp.single i 1 : σ →₀ ℕ)
    change a * (∏ j, uvNormalMoment (m j)) = a * (s i : ℝ) * (∏ j, uvNormalMoment (n j))
    have hProd (r : σ →₀ ℕ) : (∏ j, uvNormalMoment (r j)) =
        (∏ j ∈ (univ : Finset σ).erase i, uvNormalMoment (r j)) * uvNormalMoment (r i) :=
      (prod_erase_mul _ _ (mem_univ i)).symm
    have hSame : (∏ j ∈ (univ : Finset σ).erase i, uvNormalMoment (m j)) =
        ∏ j ∈ (univ : Finset σ).erase i, uvNormalMoment (n j) := by
      apply prod_congr rfl
      intro j hj
      have hne : i ≠ j := (mem_erase.mp hj).1.symm
      simp [m, n, Finsupp.single_eq_of_ne hne]
    have hmi : m i = s i + 1 := by simp [m, Nat.add_comm]
    have hni : n i = s i - 1 := by simp [n]
    rw [hProd m, hProd n, hSame, hmi, hni, uvNormalMoment_succ]
    ring
  | add p q hp hq => simp only [mul_add, map_add, hp, hq]

omit [DecidableEq σ] in
@[simp] theorem uvGaussianExpectation_one : uvGaussianExpectation (1 : MvPolynomial σ ℝ) = 1 := by
  change uvGaussianExpectation (monomial 0 1 : MvPolynomial σ ℝ) = 1
  rw [uvGaussianExpectation_monomial]
  simp

omit [DecidableEq σ] in
theorem uvGaussianExpectation_C_mul (a : ℝ) (p : MvPolynomial σ ℝ) :
    uvGaussianExpectation (C a * p) = a * uvGaussianExpectation p := by
  rw [← MvPolynomial.smul_eq_C_mul, map_smul, smul_eq_mul]

/-- A real linear observation of a finite independent Gaussian array. -/
noncomputable def uvGaussianLinear (a : σ → ℝ) : MvPolynomial σ ℝ :=
  ∑ i, C (a i) * MvPolynomial.X i

theorem uvGaussianLinear_pderiv (r : σ) (a : σ → ℝ) :
    pderiv r (uvGaussianLinear a) = C (a r) := by
  rw [uvGaussianLinear, map_sum, sum_eq_single r]
  · simp
  · intro j _ hj
    simp [pderiv_X_of_ne hj]
  · simp

omit [Fintype σ] [DecidableEq σ] in
theorem uvPolynomialDerivative_prod {I : Type*} [DecidableEq I] (r : σ)
    (s : Finset I) (f : I → MvPolynomial σ ℝ) :
    pderiv r (∏ i ∈ s, f i) = ∑ i ∈ s, pderiv r (f i) * ∏ j ∈ s.erase i, f j := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha, pderiv_mul, ih, sum_insert ha, erase_insert ha, mul_sum]
    congr 1
    apply sum_congr rfl
    intro i hi
    have hne : a ≠ i := fun e => ha (e ▸ hi)
    have hnot : a ∉ s.erase i := fun hm => ha (mem_of_mem_erase hm)
    rw [erase_insert_of_ne hne, prod_insert hnot]
    ring

/-- The Gaussian Wick recurrence for any finite list of real linear
    observations of the array. Each summand pairs the distinguished linear
    observation with one other observation and gives their covariance. -/
theorem uvGaussianLinear_Wick_recurrence {I : Type*} [DecidableEq I]
    (a : σ → ℝ) (b : I → σ → ℝ) (s : Finset I) :
    uvGaussianExpectation (uvGaussianLinear a * ∏ j ∈ s, uvGaussianLinear (b j)) =
      ∑ j ∈ s, (∑ r, a r * b j r) *
        uvGaussianExpectation (∏ i ∈ s.erase j, uvGaussianLinear (b i)) := by
  let w := ∏ j ∈ s, uvGaussianLinear (b j)
  change uvGaussianExpectation ((∑ r, C (a r) * MvPolynomial.X r) * w) = _
  rw [sum_mul, map_sum]
  calc
    _ = ∑ r, ∑ j ∈ s, (a r * b j r) *
        uvGaussianExpectation (∏ i ∈ s.erase j, uvGaussianLinear (b i)) := by
      apply sum_congr rfl
      intro r _
      rw [mul_assoc, uvGaussianExpectation_C_mul, uvGaussianExpectation_coordinate_IBP]
      dsimp only [w]
      rw [uvPolynomialDerivative_prod, map_sum, mul_sum]
      simp_rw [uvGaussianLinear_pderiv, uvGaussianExpectation_C_mul, mul_assoc]
    _ = _ := by rw [sum_comm]; simp_rw [sum_mul]

/-- Sum over real covariance pairings, formed by repeatedly selecting the
    least remaining observation and its partner. -/
noncomputable def uvRealWickSum {I : Type*} [LinearOrder I] (cov : I → I → ℝ) (s : Finset I) : ℝ :=
  if h : s.Nonempty then
    let i := s.min' h
    ∑ j ∈ (s.erase i).attach, cov i j.1 * uvRealWickSum cov ((s.erase i).erase j.1)
  else 1
termination_by s.card
decreasing_by
  exact (card_erase_lt_of_mem j.2).trans (card_erase_lt_of_mem (min'_mem _ _))

/-- Wick's formula for actual products of arbitrary real linear
    observations of a finite independent Gaussian array. -/
theorem uvGaussianLinear_Wick_pairing_sum {I : Type*} [LinearOrder I]
    (a : I → σ → ℝ) (s : Finset I) :
    uvGaussianExpectation (∏ i ∈ s, uvGaussianLinear (a i)) =
      uvRealWickSum (fun i j => ∑ r, a i r * a j r) s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : s.Nonempty
    · let i := s.min' h
      have hi : i ∈ s := min'_mem s h
      have hEr : i ∉ s.erase i := not_mem_erase _ _
      have hIns : insert i (s.erase i) = s := insert_erase hi
      nth_rw 1 [← hIns]
      rw [prod_insert hEr, uvGaussianLinear_Wick_recurrence]
      rw [uvRealWickSum, dif_pos h]
      dsimp only
      rw [Finset.sum_attach (s.erase i) (fun j => (∑ r, a i r * a j r) *
        uvRealWickSum (fun i j => ∑ r, a i r * a j r) ((s.erase i).erase j))]
      apply sum_congr rfl
      intro j hj
      have hlt : (s.erase i).erase j ⊂ s :=
        Finset.ssubset_of_subset_of_ssubset (erase_subset _ _) (erase_ssubset hi)
      rw [ih _ hlt]
    · rw [Finset.not_nonempty_iff_eq_empty.mp h]
      simp [uvRealWickSum]

/-- The coordinate integral form of Wick's formula, with the covariances
    computed directly from the coefficients of the observed Gaussian array. -/
theorem uvGaussianLinear_integral_Wick {I : Type*} [LinearOrder I]
    (a : I → σ → ℝ) (s : Finset I) :
    (∫ x : σ → ℝ, (∏ i ∈ s, ∑ r, a i r * x r) ∂uvGaussianArray) =
      uvRealWickSum (fun i j => ∑ r, a i r * a j r) s := by
  have h := uvGaussianLinear_Wick_pairing_sum a s
  change (∫ x, MvPolynomial.eval x (∏ i ∈ s, uvGaussianLinear (a i)) ∂uvGaussianArray) = _ at h
  simpa only [map_prod, uvGaussianLinear, map_sum, map_mul, MvPolynomial.eval_C,
    MvPolynomial.eval_X] using h

/-- Wick's formula also applies when the evaluations are realized on a
    different probability space with the same linear Gaussian array law. -/
theorem uvGaussianLinear_integral_Wick_of_law {I Ω : Type*} [LinearOrder I]
    [MeasurableSpace Ω] (P : Measure Ω) (Y : Ω → I → ℝ) (hY : Measurable Y)
    (a : I → σ → ℝ) (s : Finset I)
    (hLaw : P.map Y = (uvGaussianArray (ι := σ)).map (fun x i => ∑ r, a i r * x r)) :
    (∫ ω, ∏ i ∈ s, Y ω i ∂P) = uvRealWickSum (fun i j => ∑ r, a i r * a j r) s := by
  have hF : Measurable (fun z : I → ℝ => ∏ i ∈ s, z i) := by fun_prop
  have hA : Measurable (fun x : σ → ℝ => fun i => ∑ r, a i r * x r) := by fun_prop
  calc
    _ = ∫ z : I → ℝ, (∏ i ∈ s, z i) ∂(P.map Y) :=
      (integral_map hY.aemeasurable hF.aestronglyMeasurable).symm
    _ = ∫ x : σ → ℝ, (∏ i ∈ s, ∑ r, a i r * x r) ∂uvGaussianArray := by
      rw [hLaw, integral_map hA.aemeasurable hF.aestronglyMeasurable]
    _ = _ := uvGaussianLinear_integral_Wick a s

end GaussianArrays

end PAM4D
