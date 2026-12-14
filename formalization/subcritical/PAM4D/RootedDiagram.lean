import PAM4D.DiagramEstimate
import PAM4D.WickComponents

/-!
# Rooted ordering of a retained diagram

Connected retained edges admit an order with the anchored vertex first
and every later vertex attached to an earlier one. The order preserves
the selected edge set and, for even difference kernels, its product.
-/

open Finset MeasureTheory
open scoped ENNReal NNReal

namespace PAM4D

/-- The order retains the direction in which each edge was stored in the
    finite graph. Its parent/leaf direction is used for leaf integration. -/
inductive UVRetainedOrder (V : Type*) : ℕ → Type _
  | root (v : V) : UVRetainedOrder V 0
  | attach {n : ℕ} (prev : UVRetainedOrder V n) (parent : Fin (n + 1)) (leaf : V)
      (reversed : Bool) : UVRetainedOrder V (n + 1)

section Ordering

variable {V : Type*}

/-- Convert the parent/leaf order back to the original stored edge. -/
def uvDiagramOrient (reversed : Bool) (a b : V) : V × V := if reversed then (b, a) else (a, b)

/-- Vertices in the order of addition, starting with the fixed anchor. -/
def UVRetainedOrder.labels : {n : ℕ} → UVRetainedOrder V n → Fin (n + 1) → V
  | 0, .root v => fun _ => v
  | _ + 1, .attach prev _ leaf _ => Fin.snoc prev.labels leaf

/-- The retained edge set in the original vertex labels and orientation. -/
def UVRetainedOrder.edges [DecidableEq V] : {n : ℕ} → UVRetainedOrder V n → Finset (V × V)
  | 0, .root _ => ∅
  | _ + 1, .attach prev p v r => insert (uvDiagramOrient r (prev.labels p) v) prev.edges

/-- Forget the vertex names, retaining the actual kind of every chosen
    edge as required for the weighted tree integral. -/
def UVRetainedOrder.tree (kind : V × V → UVDiagramEdge) : {n : ℕ} → UVRetainedOrder V n → UVRetainedTree n
  | 0, .root _ => .root
  | _ + 1, .attach prev p v r => .attach (prev.tree kind) p (kind (uvDiagramOrient r (prev.labels p) v))

private theorem uvRetainedOrder_snoc_injective {n : ℕ} {l : Fin n → V} {v : V}
    (hl : Function.Injective l) (hv : ∀ i, l i ≠ v) : Function.Injective (Fin.snoc l v) := by
  intro i j
  refine Fin.lastCases ?_ (fun i => ?_) i
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · intro; rfl
    · intro h
      rw [Fin.snoc_last, Fin.snoc_castSucc] at h
      exact (hv j h.symm).elim
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · intro h
      rw [Fin.snoc_last, Fin.snoc_castSucc] at h
      exact (hv i h).elim
    · intro h
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at h
      exact congrArg Fin.castSucc (hl h)

private theorem uvRetainedOrder_image_snoc [DecidableEq V] {n : ℕ} (l : Fin n → V) (v : V) :
    univ.image (Fin.snoc l v) = insert v (univ.image l) := by
  ext w
  constructor
  · intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
    refine Fin.lastCases (motive := fun i => Fin.snoc (α := fun _ => V) l v i = w → w ∈ insert v (univ.image l))
      ?_ (fun j => ?_) i hi
    · intro h
      rw [Fin.snoc_last] at h
      exact mem_insert.mpr (Or.inl h.symm)
    · intro h
      rw [Fin.snoc_castSucc] at h
      exact mem_insert_of_mem (Finset.mem_image.mpr ⟨j, mem_univ _, h⟩)
  · intro h
    rcases mem_insert.mp h with rfl | h
    · exact Finset.mem_image.mpr ⟨Fin.last n, mem_univ _, Fin.snoc_last _ _⟩
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
      exact Finset.mem_image.mpr ⟨i.castSucc, mem_univ _, (Fin.snoc_castSucc _ _ _).trans hi⟩

private theorem uvRetainedOrder_first_snoc {n : ℕ} (l : Fin (n + 1) → V) (v : V) :
    Fin.snoc (α := fun _ => V) l v (0 : Fin (n + 2)) = l 0 := by
  have h : (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc := rfl
  rw [h, Fin.snoc_castSucc]

/-- The spanning-growth certificate yields an explicit rooted ordering of
    its full selected edge set with no loss of labels. -/
theorem uvSpanningGrowth_retainedOrder [DecidableEq V] {edges T : Finset (V × V)}
    {root : V} {S : Finset V} (h : UVSpanningGrowth edges root S T) :
    ∃ (n : ℕ) (order : UVRetainedOrder V n),
      Function.Injective order.labels ∧ univ.image order.labels = S ∧
      order.labels 0 = root ∧ order.edges = T := by
  induction h with
  | root =>
    refine ⟨0, .root root, ?_, ?_, rfl, rfl⟩
    · intro a b _
      exact Fin.ext (by have ha := a.isLt; have hb := b.isLt; omega)
    · ext v
      simp [UVRetainedOrder.labels]
  | @attach S T a b e _ ha hb he hor ih =>
    obtain ⟨n, O, hInj, hCover, hRoot, hEdges⟩ := ih
    have ha' : a ∈ univ.image O.labels := hCover ▸ ha
    obtain ⟨p, _, hp⟩ := mem_image.mp ha'
    have hb' (j : Fin (n + 1)) : O.labels j ≠ b := by
      intro hEq
      exact hb (hCover ▸ (mem_image.mpr ⟨j, mem_univ _, hEq⟩ : b ∈ univ.image O.labels))
    let r : Bool := if e = (a, b) then false else true
    have hOrient : uvDiagramOrient r (O.labels p) b = e := by
      rw [hp]
      by_cases h : e = (a, b)
      · simp [r, h, uvDiagramOrient]
      · have h' := hor.resolve_left h
        have hr : r = true := if_neg h
        rw [hr]
        exact h'.symm
    refine ⟨n + 1, .attach O p b r, uvRetainedOrder_snoc_injective hInj hb', ?_, ?_, ?_⟩
    · simp only [UVRetainedOrder.labels, uvRetainedOrder_image_snoc, hCover]
    · simpa only [UVRetainedOrder.labels, uvRetainedOrder_first_snoc] using hRoot
    · simp only [UVRetainedOrder.edges, hOrient, hEdges]

/-- Any finite connected set of marked edges yields a rooted spanning
    order. Its vertices are all labeled exactly once. -/
theorem uvConnected_retainedOrder [Fintype V] [DecidableEq V] (edges : Finset (V × V)) (root : V)
    (hConn : ∀ v, UVReach edges root v) :
    ∃ (n : ℕ) (order : UVRetainedOrder V n),
      Function.Bijective order.labels ∧ order.labels 0 = root ∧
      order.edges ⊆ edges ∧ n + 1 = Fintype.card V := by
  obtain ⟨T, hT, hSub, _⟩ := uvConnected_spanningGrowth hConn
  obtain ⟨n, O, hInj, hCover, hRoot, hEdges⟩ := uvSpanningGrowth_retainedOrder hT
  have hSurj : Function.Surjective O.labels := by
    intro v
    obtain ⟨i, _, hi⟩ := mem_image.mp (hCover ▸ (mem_univ v))
    exact ⟨i, hi⟩
  have hBij : Function.Bijective O.labels := ⟨hInj, hSurj⟩
  exact ⟨n, O, hBij, hRoot, hEdges ▸ hSub,
    by simpa only [Fintype.card_fin] using Fintype.card_congr (Equiv.ofBijective _ hBij)⟩

/-- If the connected retained graph already has one fewer edges than
    vertices, its rooted order preserves every edge. -/
theorem uvConnected_counted_retainedOrder [Fintype V] [DecidableEq V]
    (edges : Finset (V × V)) (root : V) (hConn : ∀ v, UVReach edges root v)
    (hCount : edges.card + 1 = Fintype.card V) :
    ∃ (n : ℕ) (order : UVRetainedOrder V n),
      Function.Bijective order.labels ∧ order.labels 0 = root ∧
      order.edges = edges ∧ n + 1 = Fintype.card V := by
  obtain ⟨T, hT, hSub, hCard⟩ := uvConnected_spanningGrowth hConn
  have hEq : T = edges := Finset.eq_of_subset_of_card_le hSub (by omega)
  obtain ⟨n, O, hInj, hCover, hRoot, hEdges⟩ := uvSpanningGrowth_retainedOrder hT
  have hSurj : Function.Surjective O.labels := by
    intro v
    obtain ⟨i, _, hi⟩ := mem_image.mp (hCover ▸ (mem_univ v))
    exact ⟨i, hi⟩
  have hBij : Function.Bijective O.labels := ⟨hInj, hSurj⟩
  exact ⟨n, O, hBij, hRoot, hEdges.trans hEq,
    by simpa only [Fintype.card_fin] using Fintype.card_congr (Equiv.ofBijective _ hBij)⟩

private theorem uvRetainedOrder_edge_endpoints [DecidableEq V] {n : ℕ}
    (O : UVRetainedOrder V n) (e : V × V) (he : e ∈ O.edges) :
    e.1 ∈ univ.image O.labels ∧ e.2 ∈ univ.image O.labels := by
  induction O with
  | root v => simp [UVRetainedOrder.edges] at he
  | @attach n O p v r ih =>
    rw [UVRetainedOrder.edges] at he
    rw [UVRetainedOrder.labels, uvRetainedOrder_image_snoc]
    rcases mem_insert.mp he with rfl | he
    · have hp : O.labels p ∈ univ.image O.labels := mem_image.mpr ⟨p, mem_univ _, rfl⟩
      cases r <;> simp [uvDiagramOrient, hp]
    · exact ⟨mem_insert_of_mem (ih he).1, mem_insert_of_mem (ih he).2⟩

/-- Reordering a retained graph preserves the actual product of its
    oriented kernels. Reversing an edge for leaf integration uses only
    evenness of that edge's difference kernel. -/
theorem uvRetainedOrder_tree_integrand_eq_product [DecidableEq V] {X : Type*} [AddCommGroup X]
    (kind : V × V → UVDiagramEdge) (J : UVDiagramEdge → X → ℂ)
    (hEven : ∀ k x, J k (-x) = J k x) {n : ℕ} (O : UVRetainedOrder V n)
    (hInj : Function.Injective O.labels) (z : V → X) :
    (O.tree kind).integrand J (fun i => z (O.labels i)) =
      ∏ e ∈ O.edges, J (kind e) (z e.1 - z e.2) := by
  induction O with
  | root v => simp [UVRetainedOrder.tree, UVRetainedTree.integrand, UVRetainedOrder.edges]
  | @attach n O p v r ih =>
    have hOldInj : Function.Injective O.labels := by
      intro a b hab
      have h := hInj (a₁ := a.castSucc) (a₂ := b.castSucc) (by
        simpa only [UVRetainedOrder.labels, Fin.snoc_castSucc] using hab)
      exact Fin.ext (congrArg (fun i : Fin (n + 2) => i.val) h)
    have hFresh : v ∉ univ.image O.labels := by
      intro h
      obtain ⟨a, _, hae⟩ := mem_image.mp h
      have hi := hInj (a₁ := a.castSucc) (a₂ := Fin.last (n + 1)) (by
        simpa only [UVRetainedOrder.labels, Fin.snoc_castSucc, Fin.snoc_last] using hae)
      have hh := congrArg Fin.val hi
      change a.val = n + 1 at hh
      have ha := a.isLt
      omega
    let e := uvDiagramOrient r (O.labels p) v
    have hNew : e ∉ O.edges := by
      intro he
      have he := uvRetainedOrder_edge_endpoints O e he
      cases r
      · exact hFresh he.2
      · exact hFresh he.1
    have hInit : Fin.init (fun i => z ((UVRetainedOrder.attach O p v r).labels i)) =
        fun i => z (O.labels i) := by
      funext i
      simp [Fin.init, UVRetainedOrder.labels]
    have hLast : z ((UVRetainedOrder.attach O p v r).labels (Fin.last (n + 1))) = z v := by
      simp [UVRetainedOrder.labels]
    rw [UVRetainedOrder.tree, UVRetainedTree.integrand, hInit, hLast, ih hOldInj, UVRetainedOrder.edges,
      prod_insert hNew]
    rw [mul_comm]
    congr 1
    cases r
    · rfl
    · change J (kind (v, O.labels p)) (z (O.labels p) - z v) =
        J (kind (v, O.labels p)) (z v - z (O.labels p))
      rw [← neg_sub, hEven]

end Ordering

section AnchoredReindexing

variable {V X : Type*} [DecidableEq V] [MeasurableSpace X]

/-- The anchor is omitted from the integration coordinates. -/
def uvAnchoredAssign (root : V) (x : X) (f : {v : V // v ≠ root} → X) : V → X :=
  fun v => if h : v = root then x else f ⟨v, h⟩

omit [DecidableEq V] in
private theorem uvRetainedOrder_tail_ne {n : ℕ} (O : UVRetainedOrder V n)
    (hInj : Function.Injective O.labels) {root : V} (hRoot : O.labels 0 = root) (i : Fin n) :
    O.labels i.succ ≠ root := by
  intro hEq
  exact Fin.succ_ne_zero i (hInj (hEq.trans hRoot.symm))

/-- A rooted labeling gives a bijection between the nonzero ordered
    coordinates and the nonanchor labels of the original graph. -/
noncomputable def uvRetainedOrder_tailEquiv {n : ℕ} (O : UVRetainedOrder V n)
    (hBij : Function.Bijective O.labels) {root : V} (hRoot : O.labels 0 = root) : Fin n ≃ {v : V // v ≠ root} := by
  refine Equiv.ofBijective
    (fun i => ⟨O.labels i.succ, uvRetainedOrder_tail_ne O hBij.1 hRoot i⟩) ⟨?_, ?_⟩
  · intro a b hab
    apply Fin.ext
    have h := hBij.1 (congrArg Subtype.val hab)
    have hv := congrArg (fun i : Fin (n + 1) => i.val) h
    change a.val + 1 = b.val + 1 at hv
    omega
  · intro b
    obtain ⟨j, hj⟩ := hBij.2 b.1
    have hj₀ : j ≠ 0 := by
      intro he
      exact b.2 (hj.symm.trans (he ▸ hRoot))
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hj₀
    exact ⟨i, Subtype.ext hj⟩

omit [MeasurableSpace X] in
theorem uvRetainedOrder_cons_tail {n : ℕ} (O : UVRetainedOrder V n)
    (hBij : Function.Bijective O.labels) {root : V} (hRoot : O.labels 0 = root)
    (x : X) (f : {v : V // v ≠ root} → X) :
    Fin.cons x (fun i => f (uvRetainedOrder_tailEquiv O hBij hRoot i)) =
      fun i => uvAnchoredAssign root x f (O.labels i) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [uvAnchoredAssign, hRoot]
  · simp [uvAnchoredAssign, uvRetainedOrder_tail_ne O hBij.1 hRoot,
      uvRetainedOrder_tailEquiv, Equiv.ofBijective]

/-- Reindexing by the rooted order preserves the anchored finite product
    measure, so the ordered leaf bound applies to the original graph. -/
theorem uvRetainedOrder_anchored_reindex [Fintype V] (μ : Measure X) [SigmaFinite μ]
    {n : ℕ} (O : UVRetainedOrder V n) (hBij : Function.Bijective O.labels)
    {root : V} (hRoot : O.labels 0 = root) (x : X) (f : (Fin (n + 1) → X) → ℝ≥0∞) :
    (∫⁻ y : Fin n → X, f (Fin.cons x y) ∂Measure.pi (fun _ => μ)) =
      ∫⁻ y : {v : V // v ≠ root} → X, f (fun i => uvAnchoredAssign root x y (O.labels i))
        ∂Measure.pi (fun _ => μ) := by
  let e := uvRetainedOrder_tailEquiv O hBij hRoot
  let E : (Fin n → X) ≃ᵐ ({v : V // v ≠ root} → X) := MeasurableEquiv.piCongrLeft (fun _ => X) e
  have hMp : MeasurePreserving E.symm (Measure.pi (fun _ : {v : V // v ≠ root} => μ))
      (Measure.pi (fun _ : Fin n => μ)) := (measurePreserving_piCongrLeft (fun _ => μ) e).symm
  calc
    _ = ∫⁻ y : {v : V // v ≠ root} → X, f (Fin.cons x (E.symm y)) ∂Measure.pi (fun _ => μ) :=
      (hMp.lintegral_comp_emb E.symm.measurableEmbedding (fun y => f (Fin.cons x y))).symm
    _ = _ := by
      apply lintegral_congr
      intro y
      change f (Fin.cons x (fun i => y (e i))) = _
      rw [uvRetainedOrder_cons_tail O hBij hRoot]

end AnchoredReindexing

section LabeledDiagram

variable {V X : Type*} [Fintype V] [DecidableEq V] [PseudoMetricSpace X]
  [AddCommGroup X] [IsTopologicalAddGroup X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

/-- Diameter in the original names of the diagram vertices. -/
noncomputable def uvLabeledDiameter (root : V) (x : V → X) : ℝ :=
  (univ : Finset (V × V)).sup' ⟨(root, root), mem_univ _⟩ (fun e => dist (x e.1) (x e.2))

omit [DecidableEq V] [AddCommGroup X] [IsTopologicalAddGroup X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] in
theorem uvLabeledDiameter_reindex {n : ℕ} (O : UVRetainedOrder V n)
    (hBij : Function.Bijective O.labels) (root : V) (x : V → X) :
    uvVertexDiameter (fun i => x (O.labels i)) = uvLabeledDiameter root x := by
  unfold uvVertexDiameter uvLabeledDiameter
  apply le_antisymm
  · apply Finset.sup'_le
    intro p _
    exact Finset.le_sup' (fun e : V × V => dist (x e.1) (x e.2)) (mem_univ (O.labels p.1, O.labels p.2))
  · apply Finset.sup'_le
    intro e _
    obtain ⟨i, hi⟩ := hBij.2 e.1
    obtain ⟨j, hj⟩ := hBij.2 e.2
    rw [← hi, ← hj]
    exact Finset.le_sup' (fun p : Fin (n + 1) × Fin (n + 1) => dist (x (O.labels p.1)) (x (O.labels p.2)))
      (mem_univ (i, j))

/-- The rooted estimate's original spatial amplitude, with the retained
    graph kept in its original vertex names. -/
noncomputable def uvLabeledDiagramMass (μ : Measure X) (P : ℝ) (root : V)
    (edges : Finset (V × V)) (kind : V × V → UVDiagramEdge) (J : UVDiagramEdge → X → ℂ)
    {q : ℕ} (unused : Fin q → V × V) (x : X) : ℝ≥0∞ :=
  ∫⁻ y : {v : V // v ≠ root} → X,
    let z := uvAnchoredAssign root x y
    ENNReal.ofReal ((1 + uvLabeledDiameter root z) ^ P *
      ‖(∏ e ∈ edges, J (kind e) (z e.1 - z e.2)) *
        (∏ i : Fin q, J .covariance (z (unused i).1 - z (unused i).2))‖)
      ∂Measure.pi (fun _ => μ)

omit [IsTopologicalAddGroup X] [SecondCountableTopology X] [BorelSpace X] in
/-- Reordering retains the diagram's amplitude, diameter and anchored
    product measure, including the covariance factors outside the tree. -/
theorem uvLabeledDiagramMass_reindex (μ : Measure X) [SigmaFinite μ] (P : ℝ)
    (root : V) (kind : V × V → UVDiagramEdge) (J : UVDiagramEdge → X → ℂ)
    (hEven : ∀ k x, J k (-x) = J k x) {n q : ℕ} (O : UVRetainedOrder V n)
    (hBij : Function.Bijective O.labels) (hRoot : O.labels 0 = root)
    (unused : Fin q → V × V) (x : X) :
    let e := Equiv.ofBijective O.labels hBij
    let u : Fin q → Fin (n + 1) × Fin (n + 1) := fun j =>
      (e.symm (unused j).1, e.symm (unused j).2)
    uvDiagramAnchoredMass μ P (O.tree kind) J u x = uvLabeledDiagramMass μ P root O.edges kind J unused x := by
  let e := Equiv.ofBijective O.labels hBij
  let u : Fin q → Fin (n + 1) × Fin (n + 1) := fun j => (e.symm (unused j).1, e.symm (unused j).2)
  change uvDiagramAnchoredMass μ P (O.tree kind) J u x = uvLabeledDiagramMass μ P root O.edges kind J unused x
  let F : (Fin (n + 1) → X) → ℝ≥0∞ := fun z =>
    ENNReal.ofReal ((1 + uvVertexDiameter z) ^ P * ‖uvDiagramKernelProduct (O.tree kind) J u z‖)
  unfold uvDiagramAnchoredMass uvLabeledDiagramMass
  change (∫⁻ y : Fin n → X, F (Fin.cons x y) ∂Measure.pi (fun _ => μ)) = _
  rw [uvRetainedOrder_anchored_reindex μ O hBij hRoot x F]
  apply lintegral_congr
  intro y
  let z := uvAnchoredAssign root x y
  have hUnused : (∏ i : Fin q, J .covariance (z (O.labels (u i).1) - z (O.labels (u i).2))) =
      ∏ i : Fin q, J .covariance (z (unused i).1 - z (unused i).2) := by
    apply Finset.prod_congr rfl
    intro i _
    change J .covariance (z (e (e.symm (unused i).1)) - z (e (e.symm (unused i).2))) = _
    rw [e.apply_symm_apply, e.apply_symm_apply]
  change ENNReal.ofReal ((1 + uvVertexDiameter (fun i => z (O.labels i))) ^ P *
    ‖uvDiagramKernelProduct (O.tree kind) J u (fun i => z (O.labels i))‖) = _
  rw [uvLabeledDiameter_reindex O hBij root z, uvDiagramKernelProduct,
    uvRetainedOrder_tree_integrand_eq_product kind J hEven O hBij.1 z, hUnused]

/-- The weighted bound on the actual retained graph, with no supplied
    ordering. Connectedness and the edge count supply the rooted order;
    the surviving covariance factors are then bounded in supremum norm. -/
theorem uvLabeledDiagramMass_le (μ : Measure X) [SigmaFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
    {P : ℝ} (hP : 0 ≤ P) (root : V) (edges : Finset (V × V))
    (kind : V × V → UVDiagramEdge) (J : UVDiagramEdge → X → ℂ)
    (hEven : ∀ k x, J k (-x) = J k x) (hJ : ∀ k, Measurable (J k)) (C : ℝ≥0)
    (hDist : ∀ x y : X, dist x y = dist (x - y) 0)
    (hMass : ∀ k, (∫⁻ y, ENNReal.ofReal ((1 + dist y 0) ^ P) * ENNReal.ofReal ‖J k y‖ ∂μ) ≤ (C : ℝ≥0∞))
    (hSup : ∀ y, ‖J .covariance y‖ ≤ (C : ℝ)) (hConn : ∀ v, UVReach edges root v)
    (hCount : edges.card + 1 = Fintype.card V) {q : ℕ} (unused : Fin q → V × V) (x : X) :
    uvLabeledDiagramMass μ P root edges kind J unused x ≤ ((C ^ (edges.card + q) : ℝ≥0) : ℝ≥0∞) := by
  obtain ⟨n, O, hBij, hRoot, hEdges, hN⟩ := uvConnected_counted_retainedOrder edges root hConn hCount
  let e := Equiv.ofBijective O.labels hBij
  let u : Fin q → Fin (n + 1) × Fin (n + 1) := fun j => (e.symm (unused j).1, e.symm (unused j).2)
  have hReindex := uvLabeledDiagramMass_reindex μ P root kind J hEven O hBij hRoot unused x
  change uvDiagramAnchoredMass μ P (O.tree kind) J u x = _ at hReindex
  rw [hEdges] at hReindex
  rw [← hReindex, ← show n = edges.card by omega]
  exact uvDiagramAnchoredMass_le μ hP J hJ C hDist hMass hSup (O.tree kind) u x

end LabeledDiagram

section RetainedSelection

variable {V I : Type*} [DecidableEq V] [DecidableEq I]

omit [DecidableEq V] in
private theorem uvReach_mono_edges {e e' : Finset (V × V)} {a b : V} (h : e ⊆ e')
    (hr : UVReach e a b) : UVReach e' a b := by
  induction hr with
  | root => exact .root
  | step _ he hdir ih => exact .step ih (h he) hdir

/-- Every vertex in a spanning-growth certificate is reachable using the
    selected edges alone. -/
theorem uvSpanningGrowth_reaches_selected {edges T : Finset (V × V)} {root : V}
    {S : Finset V} (h : UVSpanningGrowth edges root S T) : ∀ v ∈ S, UVReach T root v := by
  induction h with
  | root =>
    intro v hv
    rw [mem_singleton.mp hv]
    exact .root
  | @attach S T a b e _ ha hb he hdir ih =>
    intro v hv
    rcases mem_insert.mp hv with rfl | hv
    · exact .step (uvReach_mono_edges (subset_insert _ _) (ih a ha)) (mem_insert_self _ _) hdir
    · exact uvReach_mono_edges (subset_insert _ _) (ih v hv)

/-- Each selected edge of a spanning-growth certificate joins distinct
    vertices. -/
theorem uvSpanningGrowth_selected_ne {edges T : Finset (V × V)} {root : V}
    {S : Finset V} (h : UVSpanningGrowth edges root S T) : ∀ e ∈ T, e.1 ≠ e.2 := by
  induction h with
  | root => simp
  | @attach S T a b e _ ha hb he hdir ih =>
    intro f hf
    rcases mem_insert.mp hf with rfl | hf
    · have hne : a ≠ b := fun hab => hb (hab ▸ ha)
      rcases hdir with rfl | rfl
      · exact hne
      · exact hne.symm
    · exact ih f hf

/-- The two chain slots containing the endpoints of a diagram edge. -/
def uvSlotEdge (slot : V → I) (e : V × V) : I × I := (slot e.1, slot e.2)

/-- Connectedness of the projected covariance edges lifts to the full
    diagram once the propagators and heat edges connect every chain fiber. -/
theorem uvReach_from_slot_graph (slot : V → I) (root : V)
    (mandatory covariance : Finset (V × V))
    (hFiber : ∀ a b, slot a = slot b → UVReach mandatory a b)
    (hConn : ∀ i, UVReach (covariance.image (uvSlotEdge slot)) (slot root) i) :
    ∀ v, UVReach (mandatory ∪ covariance) root v := by
  have hLift (i : I) (h : UVReach (covariance.image (uvSlotEdge slot)) (slot root) i) :
      ∀ v, slot v = i → UVReach (mandatory ∪ covariance) root v := by
    induction h with
    | root =>
      intro v hv
      exact uvReach_mono_edges subset_union_left (hFiber root v hv.symm)
    | @step a b ee _ hIn hDir ih =>
      intro v hv
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hIn
      rcases hDir with hDir | hDir
      · have ha : slot e.1 = a := congrArg Prod.fst hDir
        have hb : slot e.2 = b := congrArg Prod.snd hDir
        have hStep : UVReach (mandatory ∪ covariance) root e.2 :=
          .step (ih e.1 ha) (mem_union_right _ he) (Or.inl rfl)
        exact uvReach_trans hStep (uvReach_mono_edges subset_union_left (hFiber e.2 v (hb.trans hv.symm)))
      · have hb : slot e.1 = b := congrArg Prod.fst hDir
        have ha : slot e.2 = a := congrArg Prod.snd hDir
        have hStep : UVReach (mandatory ∪ covariance) root e.1 :=
          .step (ih e.2 ha) (mem_union_right _ he) (Or.inr rfl)
        exact uvReach_trans hStep (uvReach_mono_edges subset_union_left (hFiber e.1 v (hb.trans hv.symm)))
  exact fun v => hLift (slot v) (hConn (slot v)) v rfl

/-- From a chosen family of projected edges select exactly one actual
    covariance edge in each of its fibers. -/
theorem uvChooseEdges_over_image (slot : V → I) (covariance : Finset (V × V))
    (projected : Finset (I × I)) (hSub : projected ⊆ covariance.image (uvSlotEdge slot)) :
    ∃ selected : Finset (V × V), selected ⊆ covariance ∧
      selected.image (uvSlotEdge slot) = projected ∧ selected.card = projected.card := by
  classical
  have hWitness (e : projected) : ∃ f ∈ covariance, uvSlotEdge slot f = e.1 :=
    Finset.mem_image.mp (hSub e.2)
  let choose : projected → V × V := fun e => Classical.choose (hWitness e)
  have hChosen (e : projected) : choose e ∈ covariance ∧ uvSlotEdge slot (choose e) = e.1 :=
    Classical.choose_spec (hWitness e)
  have hInj : Function.Injective choose := by
    intro e f hef
    exact Subtype.ext (((hChosen e).2.symm.trans (congrArg (uvSlotEdge slot) hef)).trans (hChosen f).2)
  let selected := (univ : Finset projected).image choose
  refine ⟨selected, ?_, ?_, by simpa [selected] using Finset.card_image_of_injective univ hInj⟩
  · intro e he
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp he
    exact (hChosen f).1
  · ext a
    constructor
    · intro ha
      obtain ⟨e, he, rfl⟩ := mem_image.mp ha
      obtain ⟨f, _, rfl⟩ := mem_image.mp he
      rw [(hChosen f).2]
      exact f.2
    · intro ha
      exact mem_image.mpr ⟨choose ⟨a, ha⟩,
        mem_image.mpr ⟨⟨a, ha⟩, mem_univ _, rfl⟩, (hChosen ⟨a, ha⟩).2⟩

/-- Choose `k-1` actual covariance edges over the prescribed chain/heat
    forest. The retained graph contains every mandatory edge, is connected,
    and has exactly one fewer edges than vertices. -/
theorem uvSelectRetainedDiagram [Fintype V] [Fintype I] (slot : V → I) (root : V)
    (mandatory covariance : Finset (V × V))
    (hMandatory : ∀ e ∈ mandatory, slot e.1 = slot e.2)
    (hFiber : ∀ a b, slot a = slot b → UVReach mandatory a b)
    (hCount : mandatory.card + Fintype.card I = Fintype.card V)
    (hConn : ∀ i, UVReach (covariance.image (uvSlotEdge slot)) (slot root) i) :
    ∃ selected : Finset (V × V), selected ⊆ covariance ∧ Disjoint mandatory selected ∧
      selected.card + 1 = Fintype.card I ∧ (∀ v, UVReach (mandatory ∪ selected) root v) ∧
      (mandatory ∪ selected).card + 1 = Fintype.card V := by
  obtain ⟨projected, hGrowth, hSub, hCard⟩ := uvConnected_spanningGrowth hConn
  obtain ⟨selected, hSelected, hProjected, hSelectedCard⟩ :=
    uvChooseEdges_over_image slot covariance projected hSub
  have hDisjoint : Disjoint mandatory selected := by
    apply Finset.disjoint_left.mpr
    intro e he₁ he₂
    have hProj : uvSlotEdge slot e ∈ projected := hProjected ▸ mem_image_of_mem _ he₂
    exact uvSpanningGrowth_selected_ne hGrowth _ hProj (hMandatory e he₁)
  have hSelConn (i : I) : UVReach (selected.image (uvSlotEdge slot)) (slot root) i := by
    rw [hProjected]
    exact uvSpanningGrowth_reaches_selected hGrowth i (mem_univ _)
  refine ⟨selected, hSelected, hDisjoint, by omega,
    uvReach_from_slot_graph slot root mandatory selected hFiber hSelConn, ?_⟩
  rw [card_union_of_disjoint hDisjoint]
  omega

end RetainedSelection

section FullDiagram

variable {V I X : Type*} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
  [PseudoMetricSpace X] [AddCommGroup X] [IsTopologicalAddGroup X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

/-- The complete weighted diagram in its original vertex names, retaining
    each required propagator and heat kernel and every covariance factor. -/
noncomputable def uvFullDiagramMass (μ : Measure X) (P : ℝ) (root : V)
    (mandatory covariance : Finset (V × V)) (kind : V × V → UVDiagramEdge)
    (J : UVDiagramEdge → X → ℂ) (x : X) : ℝ≥0∞ :=
  ∫⁻ y : {v : V // v ≠ root} → X,
    let z := uvAnchoredAssign root x y
    ENNReal.ofReal ((1 + uvLabeledDiameter root z) ^ P *
      ‖(∏ e ∈ mandatory, J (kind e) (z e.1 - z e.2)) *
        (∏ e ∈ covariance, J .covariance (z e.1 - z e.2))‖)
      ∂Measure.pi (fun _ => μ)

/-- The complete weighted diagram is bounded by the common kernel bound
    raised to the total number of mandatory and covariance factors. The
    rooted tree is selected from the diagram in the proof, with every
    propagator and exterior heat edge retained. -/
theorem uvFullDiagramMass_le (μ : Measure X) [SigmaFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
    {P : ℝ} (hP : 0 ≤ P) (slot : V → I) (root : V) (mandatory covariance : Finset (V × V))
    (kind : V × V → UVDiagramEdge) (J : UVDiagramEdge → X → ℂ)
    (hEven : ∀ k x, J k (-x) = J k x) (hJ : ∀ k, Measurable (J k)) (C : ℝ≥0)
    (hDist : ∀ x y : X, dist x y = dist (x - y) 0)
    (hMass : ∀ k, (∫⁻ y, ENNReal.ofReal ((1 + dist y 0) ^ P) * ENNReal.ofReal ‖J k y‖ ∂μ) ≤ (C : ℝ≥0∞))
    (hSup : ∀ y, ‖J .covariance y‖ ≤ (C : ℝ))
    (hMandatory : ∀ e ∈ mandatory, slot e.1 = slot e.2)
    (hFiber : ∀ a b, slot a = slot b → UVReach mandatory a b)
    (hCount : mandatory.card + Fintype.card I = Fintype.card V)
    (hConn : ∀ i, UVReach (covariance.image (uvSlotEdge slot)) (slot root) i) (x : X) :
    uvFullDiagramMass μ P root mandatory covariance kind J x ≤
      ((C ^ (mandatory.card + covariance.card) : ℝ≥0) : ℝ≥0∞) := by
  classical
  obtain ⟨selected, hSel, hDisj, hSelCard, hTreeConn, hTreeCard⟩ :=
    uvSelectRetainedDiagram slot root mandatory covariance hMandatory hFiber hCount hConn
  let rest := covariance \ selected
  let q := Fintype.card ↥rest
  let e : Fin q ≃ ↥rest := (Fintype.equivFin ↥rest).symm
  let unused : Fin q → V × V := fun i => (e i).1
  let k : V × V → UVDiagramEdge := fun edge => if edge ∈ selected then .covariance else kind edge
  have hRepackage : uvFullDiagramMass μ P root mandatory covariance kind J x =
      uvLabeledDiagramMass μ P root (mandatory ∪ selected) k J unused x := by
    unfold uvFullDiagramMass uvLabeledDiagramMass
    apply lintegral_congr
    intro y
    let z := uvAnchoredAssign root x y
    let covFactor : V × V → ℂ := fun edge => J .covariance (z edge.1 - z edge.2)
    have hUnused : (∏ i : Fin q, covFactor (unused i)) = ∏ edge ∈ rest, covFactor edge := by
      exact (Fintype.prod_equiv e (fun i => covFactor (unused i)) (fun p => covFactor p.1)
        (fun _ => rfl)).trans (Finset.prod_coe_sort rest covFactor)
    have hRetained : (∏ edge ∈ mandatory ∪ selected, J (k edge) (z edge.1 - z edge.2)) =
        (∏ edge ∈ mandatory, J (kind edge) (z edge.1 - z edge.2)) * ∏ edge ∈ selected, covFactor edge := by
      rw [prod_union hDisj]
      congr 1
      · exact prod_congr rfl (fun edge he => by simp [k, (Finset.disjoint_left.mp hDisj) he])
      · exact prod_congr rfl (fun edge he => by simp [k, covFactor, he])
    change ENNReal.ofReal ((1 + uvLabeledDiameter root z) ^ P *
        ‖(∏ edge ∈ mandatory, J (kind edge) (z edge.1 - z edge.2)) *
          (∏ edge ∈ covariance, covFactor edge)‖) =
      ENNReal.ofReal ((1 + uvLabeledDiameter root z) ^ P *
        ‖(∏ edge ∈ mandatory ∪ selected, J (k edge) (z edge.1 - z edge.2)) *
          (∏ i : Fin q, covFactor (unused i))‖)
    rw [hUnused, hRetained, mul_assoc, mul_comm (∏ _ ∈ selected, _), Finset.prod_sdiff hSel]
  have hRestCard : q + selected.card = covariance.card := by
    have h := Finset.card_sdiff_add_card_eq_card hSel
    simpa [q, rest] using h
  have hExponent : (mandatory ∪ selected).card + q = mandatory.card + covariance.card := by
    rw [card_union_of_disjoint hDisj]
    omega
  rw [hRepackage, ← hExponent]
  exact uvLabeledDiagramMass_le μ hP root (mandatory ∪ selected) k J hEven hJ C hDist hMass hSup
    hTreeConn hTreeCard unused x

end FullDiagram

end PAM4D
