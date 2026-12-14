import PAM4D.RootedDiagram

/-!
# The ultraviolet chain diagram

The propagator edges are the adjacent pairs in each ordered insertion
chain. Two additional vertices attach to its first and last insertions.
These mandatory edges form the forest used by the retained-diagram bound.
-/

open Finset MeasureTheory
open scoped ENNReal NNReal

namespace PAM4D

section ChainForest

variable {K : Type*} (ℓ : K → ℕ)

/-- `ℓ k` propagators give `ℓ k+1` insertion positions on chain `k`. -/
abbrev UVChainInsertion := Σ k : K, Fin (ℓ k + 1)

/-- The extra Boolean records the left and right exterior heat vertices. -/
abbrev UVChainVertex := UVChainInsertion ℓ ⊕ (K × Bool)

/-- The chain containing an insertion or an exterior endpoint. -/
def uvChainSlot : UVChainVertex ℓ → K
  | .inl a => a.1
  | .inr a => a.1

/-- The adjacent insertion pair for a chain propagator. -/
def uvChainPropagatorEdge (a : Σ k : K, Fin (ℓ k)) : UVChainVertex ℓ × UVChainVertex ℓ :=
  (.inl ⟨a.1, a.2.castSucc⟩, .inl ⟨a.1, a.2.succ⟩)

/-- The insertion to which an exterior heat vertex attaches. -/
def uvChainBoundaryInsertion (a : K × Bool) : UVChainInsertion ℓ :=
  ⟨a.1, if a.2 then Fin.last (ℓ a.1) else 0⟩

/-- One of the two exterior heat edges of a chain. -/
def uvChainHeatEdge (a : K × Bool) : UVChainVertex ℓ × UVChainVertex ℓ :=
  (.inr a, .inl (uvChainBoundaryInsertion ℓ a))

/-- Difference-kernel kinds of the mandatory edges. -/
def uvChainEdgeKind (e : UVChainVertex ℓ × UVChainVertex ℓ) : UVDiagramEdge :=
  match e.1 with
  | .inl _ => .propagator
  | .inr _ => .heat

variable [Fintype K] [DecidableEq K]

def uvChainPropagatorEdges : Finset (UVChainVertex ℓ × UVChainVertex ℓ) :=
  univ.image (uvChainPropagatorEdge ℓ)

def uvChainHeatEdges : Finset (UVChainVertex ℓ × UVChainVertex ℓ) :=
  univ.image (uvChainHeatEdge ℓ)

/-- These edges must all be kept in the spatial estimate, since the
    rescaled Green propagator need only have a weighted `L¹` bound. -/
def uvChainMandatoryEdges : Finset (UVChainVertex ℓ × UVChainVertex ℓ) :=
  uvChainPropagatorEdges ℓ ∪ uvChainHeatEdges ℓ

omit [Fintype K] [DecidableEq K] in
omit [Fintype K] [DecidableEq K] in
private theorem uvChainPropagatorEdge_inj : Function.Injective (uvChainPropagatorEdge ℓ) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ h
  have h₁ := Sum.inl.inj (congrArg Prod.fst h)
  have hij := congrArg Sigma.fst h₁
  dsimp only [uvChainPropagatorEdge] at h₁ hij
  subst j
  have hab : a.castSucc = b.castSucc := by simpa only [Sigma.mk.inj_iff, heq_eq_eq, true_and] using h₁
  have hab' : a = b := Fin.ext (congrArg (fun z : Fin (ℓ i + 1) => z.val) hab)
  rw [hab']

omit [Fintype K] [DecidableEq K] in
omit [Fintype K] [DecidableEq K] in
private theorem uvChainHeatEdge_inj : Function.Injective (uvChainHeatEdge ℓ) :=
  fun _ _ h => Sum.inr.inj (congrArg Prod.fst h)

private theorem uvChainMandatory_disjoint : Disjoint (uvChainPropagatorEdges ℓ) (uvChainHeatEdges ℓ) := by
  apply Finset.disjoint_left.mpr
  intro e h₁ h₂
  obtain ⟨a, _, rfl⟩ := mem_image.mp h₁
  obtain ⟨b, _, hEq⟩ := mem_image.mp h₂
  have h := congrArg Prod.fst hEq
  cases h

/-- The mandatory forest has `b+k` edges on `b+2k` vertices. -/
theorem uvChainMandatory_card :
    (uvChainMandatoryEdges ℓ).card + Fintype.card K = Fintype.card (UVChainVertex ℓ) := by
  unfold uvChainMandatoryEdges
  rw [card_union_of_disjoint (uvChainMandatory_disjoint ℓ)]
  unfold uvChainPropagatorEdges uvChainHeatEdges
  rw [card_image_of_injective _ (uvChainPropagatorEdge_inj ℓ), card_image_of_injective _ (uvChainHeatEdge_inj ℓ)]
  simp [Fintype.card_sum, Fintype.card_sigma, Fintype.card_prod, Finset.sum_add_distrib,
    Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

theorem uvChainMandatory_card_insertions :
    (uvChainMandatoryEdges ℓ).card = Fintype.card (UVChainInsertion ℓ) + Fintype.card K := by
  have h := uvChainMandatory_card ℓ
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool] at h
  omega

theorem uvChainMandatory_same_slot {e : UVChainVertex ℓ × UVChainVertex ℓ}
    (he : e ∈ uvChainMandatoryEdges ℓ) : uvChainSlot ℓ e.1 = uvChainSlot ℓ e.2 := by
  rcases mem_union.mp he with h | h
  · obtain ⟨a, _, rfl⟩ := mem_image.mp h
    rfl
  · obtain ⟨a, _, rfl⟩ := mem_image.mp h
    rfl

private theorem uvChain_reachInsertion (k : K) (j : Fin (ℓ k + 1)) :
    UVReach (uvChainMandatoryEdges ℓ) (.inl ⟨k, 0⟩) (.inl ⟨k, j⟩) := by
  have h (t : ℕ) (ht : t < ℓ k + 1) :
      UVReach (uvChainMandatoryEdges ℓ) (.inl ⟨k, 0⟩) (.inl ⟨k, ⟨t, ht⟩⟩) := by
    induction t with
    | zero => exact .root
    | succ t ih =>
      let p : Fin (ℓ k) := ⟨t, by omega⟩
      have he : uvChainPropagatorEdge ℓ ⟨k, p⟩ ∈ uvChainMandatoryEdges ℓ :=
        mem_union_left _ (mem_image_of_mem _ (mem_univ _))
      exact .step (ih (by omega)) he (Or.inl rfl)
  exact h j.val j.isLt

private theorem uvChain_reachFromFirst (a : UVChainVertex ℓ) :
    UVReach (uvChainMandatoryEdges ℓ) (.inl ⟨uvChainSlot ℓ a, 0⟩) a := by
  cases a with
  | inl a => exact uvChain_reachInsertion ℓ a.1 a.2
  | inr a =>
    have he : uvChainHeatEdge ℓ a ∈ uvChainMandatoryEdges ℓ :=
      mem_union_right _ (mem_image_of_mem _ (mem_univ _))
    exact .step (uvChain_reachInsertion ℓ a.1 (uvChainBoundaryInsertion ℓ a).2) he (Or.inr rfl)

/-- The mandatory propagator and heat edges connect each whole chain fiber. -/
theorem uvChainMandatory_fiber_connected (a b : UVChainVertex ℓ)
    (h : uvChainSlot ℓ a = uvChainSlot ℓ b) : UVReach (uvChainMandatoryEdges ℓ) a b := by
  have ha := uvReach_symm (uvChain_reachFromFirst ℓ a)
  rw [h] at ha
  exact uvReach_trans ha (uvChain_reachFromFirst ℓ b)

/-- Covariance edges live between actual insertion positions, with no
    exterior endpoint involved. -/
def uvChainCovarianceEdges (p : List (UVChainInsertion ℓ × UVChainInsertion ℓ)) :
    Finset (UVChainVertex ℓ × UVChainVertex ℓ) :=
  (p.map (fun e => (Sum.inl e.1, Sum.inl e.2))).toFinset

omit [Fintype K] in
omit [Fintype K] in
theorem uvChainCovarianceEdges_projected (p : List (UVChainInsertion ℓ × UVChainInsertion ℓ)) :
    (uvChainCovarianceEdges ℓ p).image (uvSlotEdge (uvChainSlot ℓ)) =
      diagramWickProjectedEdges Sigma.fst p := by
  ext a
  constructor
  · intro h
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu, rfl⟩)
  · intro h
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    exact Finset.mem_image.mpr ⟨_, List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu, rfl⟩), rfl⟩

omit [Fintype K] in
theorem uvChainCovarianceEdges_card_le (p : List (UVChainInsertion ℓ × UVChainInsertion ℓ)) :
    (uvChainCovarianceEdges ℓ p).card ≤ p.length := by
  unfold uvChainCovarianceEdges
  simpa only [List.length_map] using
    (List.toFinset_card_le (p.map (fun e => ((Sum.inl e.1, Sum.inl e.2) : UVChainVertex ℓ × UVChainVertex ℓ))))

end ChainForest

section ChainWickBound

variable {K I : Type*} [LinearOrder I]

/-- Each matching list contains every pair at most once and uses only
    endpoints in its specified set of Gaussian positions. -/
theorem diagramWickMatchingLists_nodup_endpoints {s : Finset I} {p : List (I × I)}
    (hp : p ∈ diagramWickMatchingLists s) : p.Nodup ∧ ∀ e ∈ p, e.1 ∈ s ∧ e.2 ∈ s := by
  classical
  induction s using Finset.strongInductionOn generalizing p with
  | _ s ih =>
    by_cases h : s.Nonempty
    · let i := s.min' h
      have hi : i ∈ s := min'_mem s h
      rw [diagramWickMatchingLists, dif_pos h] at hp
      dsimp only at hp
      obtain ⟨j, _, hj⟩ := mem_biUnion.mp hp
      obtain ⟨rest, hRest, rfl⟩ := mem_image.mp hj
      have hLt : (s.erase i).erase j.1 ⊂ s :=
        Finset.ssubset_of_subset_of_ssubset (erase_subset _ _) (erase_ssubset hi)
      obtain ⟨hNo, hSub⟩ := ih _ hLt hRest
      refine ⟨List.nodup_cons.mpr ⟨?_, hNo⟩, ?_⟩
      · intro he
        exact (not_mem_erase _ _) (mem_of_mem_erase (hSub _ he).1)
      · intro e he
        rcases List.mem_cons.mp he with rfl | he
        · exact ⟨hi, mem_of_mem_erase j.2⟩
        · exact ⟨mem_of_mem_erase (mem_of_mem_erase (hSub _ he).1),
            mem_of_mem_erase (mem_of_mem_erase (hSub _ he).2)⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp h] at hp ⊢
      simp [diagramWickMatchingLists] at hp
      simp [hp]

variable [Fintype K] [DecidableEq K] (ℓ : K → ℕ) [LinearOrder (UVChainInsertion ℓ)]

omit [Fintype K] in
theorem uvChainCovarianceEdges_card_of_matching {s : Finset (UVChainInsertion ℓ)}
    {p : List (UVChainInsertion ℓ × UVChainInsertion ℓ)} (hp : p ∈ diagramWickMatchingLists s) :
    (uvChainCovarianceEdges ℓ p).card = p.length := by
  unfold uvChainCovarianceEdges
  have hInj : Function.Injective (fun e : UVChainInsertion ℓ × UVChainInsertion ℓ =>
      ((Sum.inl e.1, Sum.inl e.2) : UVChainVertex ℓ × UVChainVertex ℓ)) := by
    intro a b h
    exact Prod.ext (Sum.inl.inj (congrArg Prod.fst h)) (Sum.inl.inj (congrArg Prod.snd h))
  rw [List.toFinset_card_of_nodup ((diagramWickMatchingLists_nodup_endpoints hp).1.map hInj), List.length_map]

variable {X : Type*} [PseudoMetricSpace X] [AddCommGroup X] [IsTopologicalAddGroup X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

/-- A connected Wick diagram of actual ordered chains with their two heat
    leaves has weighted anchored mass at most `C^(b+k+j)`, where `b` is
    the number of insertion positions, `k` the number of chains and `j`
    the number of distinct Wick pairs. -/
theorem uvConnectedChainWickDiagram_mass_le (μ : Measure X) [SigmaFinite μ]
    [μ.IsAddLeftInvariant] [μ.IsNegInvariant] {P : ℝ} (hP : 0 ≤ P)
    (J : UVDiagramEdge → X → ℂ) (hEven : ∀ k x, J k (-x) = J k x)
    (hJ : ∀ k, Measurable (J k)) (C : ℝ≥0)
    (hDist : ∀ x y : X, dist x y = dist (x - y) 0)
    (hMass : ∀ k, (∫⁻ y, ENNReal.ofReal ((1 + dist y 0) ^ P) * ENNReal.ofReal ‖J k y‖ ∂μ) ≤ (C : ℝ≥0∞))
    (hSup : ∀ y, ‖J .covariance y‖ ≤ (C : ℝ))
    (root : UVChainVertex ℓ) {s : Finset (UVChainInsertion ℓ)}
    {p : List (UVChainInsertion ℓ × UVChainInsertion ℓ)} (hp : p ∈ diagramWickMatchingLists s)
    (hConn : ∀ k, UVReach (diagramWickProjectedEdges Sigma.fst p) (uvChainSlot ℓ root) k) (x : X) :
    uvFullDiagramMass μ P root (uvChainMandatoryEdges ℓ) (uvChainCovarianceEdges ℓ p)
      (uvChainEdgeKind ℓ) J x ≤
      ((C ^ (Fintype.card (UVChainInsertion ℓ) + Fintype.card K + p.length) : ℝ≥0) : ℝ≥0∞) := by
  have hConn' : ∀ k, UVReach ((uvChainCovarianceEdges ℓ p).image (uvSlotEdge (uvChainSlot ℓ)))
      (uvChainSlot ℓ root) k := by simpa only [uvChainCovarianceEdges_projected] using hConn
  have h := uvFullDiagramMass_le μ hP (uvChainSlot ℓ) root (uvChainMandatoryEdges ℓ)
    (uvChainCovarianceEdges ℓ p) (uvChainEdgeKind ℓ) J hEven hJ C hDist hMass hSup
    (fun _ h => uvChainMandatory_same_slot ℓ h) (uvChainMandatory_fiber_connected ℓ)
    (uvChainMandatory_card ℓ) hConn' x
  simpa only [uvChainMandatory_card_insertions, uvChainCovarianceEdges_card_of_matching ℓ hp] using h

end ChainWickBound

end PAM4D
