import Mathlib.Topology.MetricSpace.Closeds
import Mathlib.Topology.Sequences

/-! Bounded active centers have an empty subsequence or compact
Hausdorff limits, with the original selected centers unchanged. -/

open Filter Function Metric Set TopologicalSpace
open EMetric (empty_or_nonempty_of_hausdorffEdist_ne_top hausdorffEdist hausdorffEdist_comm
  hausdorffEdist_image nonempty_of_hausdorffEdist_ne_top)
open scoped ENNReal Topology

noncomputable section
namespace FixedMass

set_option maxHeartbeats 850000
set_option maxRecDepth 3000

theorem exists_subsequence_active_centers {X : Type*} [MetricSpace X]
    (A : ℕ → Set X) (hA : ∀ n, IsCompact (A n))
    (K : Set X) (hK : IsCompact K) (hAK : ∀ n, A n ⊆ K) :
    ∃ θ : ℕ → ℕ, StrictMono θ ∧
      ((∀ n, A (θ n) = ∅) ∨ ∃ (B : ℕ → NonemptyCompacts X) (L : NonemptyCompacts X),
        (∀ n, (B n : Set X) = A (θ n)) ∧ (L : Set X) ⊆ K ∧
        Tendsto (fun n => hausdorffDist (B n : Set X) L) atTop (𝓝 0)) := by
  classical
  by_cases h : ∃ᶠ n in atTop, A n = ∅
  · choose s hs hEmpty using frequently_atTop.1 h
    let θ : ℕ → ℕ := fun n => Nat.rec (s 0) (fun _ x => s (x+1)) n
    have hθ : StrictMono θ := strictMono_nat_of_lt_succ fun n => by
      change θ n < s (θ n+1)
      exact (Nat.lt_succ_self _).trans_le (hs _)
    have hEq : ∀ n, A (θ n) = ∅ := by
      intro n
      cases n with
      | zero => exact hEmpty 0
      | succ n => exact hEmpty (θ n+1)
    exact ⟨θ,hθ,Or.inl hEq⟩
  · have hNonempty : ∀ᶠ n in atTop, (A n).Nonempty :=
      (not_frequently.mp h).mono fun _ hn => Set.nonempty_iff_ne_empty.mpr hn
    obtain ⟨N,hN⟩ := eventually_atTop.1 hNonempty
    letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let θ₀ (n : ℕ) := n+N
    have hθ₀ : StrictMono θ₀ := fun _ _ hnm => Nat.add_lt_add_right hnm N
    let e : K → X := Subtype.val
    let A' (n : ℕ) : NonemptyCompacts K :=
      ⟨⟨e ⁻¹' A (θ₀ n),((hA (θ₀ n)).isClosed.preimage continuous_subtype_val).isCompact⟩,by
        obtain ⟨x,hx⟩ := hN (θ₀ n) (Nat.le_add_left N n)
        exact ⟨⟨x,hAK _ hx⟩,hx⟩⟩
    obtain ⟨L,_,θ,hθ,hLim⟩ := (isCompact_univ : IsCompact (univ : Set (NonemptyCompacts K))).isSeqCompact
      (x := A') (fun _ => mem_univ _)
    let pack (C : NonemptyCompacts K) : NonemptyCompacts X :=
      ⟨⟨e '' (C : Set K),C.isCompact.image continuous_subtype_val⟩,C.nonempty.image e⟩
    let B (n : ℕ) := pack (A' (θ n))
    let L' := pack L
    have hB (n : ℕ) : (B n : Set X) = A (θ₀ (θ n)) := by
      change e '' (e ⁻¹' A (θ₀ (θ n))) = _
      rw [image_preimage_eq_inter_range,Subtype.range_coe,inter_eq_left.mpr (hAK _)]
    have hL : (L' : Set X) ⊆ K := by
      rintro x ⟨y,_,rfl⟩
      exact y.property
    have hDist : Tendsto (fun n => dist (A' (θ n)) L) atTop (𝓝 0) := by
      have hConst : Tendsto (fun _ : ℕ => L) atTop (𝓝 L) := tendsto_const_nhds
      simpa only [Function.comp_def,dist_self] using hLim.dist hConst
    have hH : Tendsto (fun n => hausdorffDist (B n : Set X) L') atTop (𝓝 0) := by
      refine hDist.congr' (.of_forall fun n => ?_)
      rw [NonemptyCompacts.dist_eq]
      change hausdorffDist (A' (θ n) : Set K) L =
        hausdorffDist (e '' (A' (θ n) : Set K)) (e '' (L : Set K))
      rw [hausdorffDist_image isometry_subtype_coe]
    exact ⟨θ₀ ∘ θ,hθ₀.comp hθ,Or.inr ⟨B,L',hB,hL,hH⟩⟩

/-- A single subsequence gives the local Hausdorff limits at every radius
and in every member of a countable family of compact enlargements. -/
theorem exists_subsequence_active_centers_countable {I X : Type*} [Countable I] [MetricSpace X]
    (A : I → ℕ → Set X) (hA : ∀ i n, IsCompact (A i n))
    (K : I → Set X) (hK : ∀ i, IsCompact (K i)) (hAK : ∀ i n, A i n ⊆ K i) :
    ∃ θ : ℕ → ℕ, StrictMono θ ∧ ∀ i,
      (∀ᶠ n in atTop, A i (θ n) = ∅) ∨ ∃ (B : ℕ → NonemptyCompacts X) (L : NonemptyCompacts X),
        (∀ᶠ n in atTop, (B n : Set X) = A i (θ n)) ∧ (L : Set X) ⊆ K i ∧
        Tendsto (fun n => hausdorffDist (B n : Set X) L) atTop (𝓝 0) := by
  classical
  letI : ∀ i, CompactSpace (K i) := fun i => isCompact_iff_compactSpace.mp (hK i)
  let e (i : I) : K i → X := Subtype.val
  let E (n : ℕ) (i : I) : Closeds (K i) :=
    ⟨e i ⁻¹' A i n,(hA i n).isClosed.preimage continuous_subtype_val⟩
  obtain ⟨F,_,θ,hθ,hLim⟩ :=
    (isCompact_univ : IsCompact (univ : Set (∀ i, Closeds (K i)))).isSeqCompact
      (x := E) (fun _ => mem_univ _)
  refine ⟨θ,hθ,fun i => ?_⟩
  let L : Set X := e i '' (F i : Set (K i))
  have hLsubset : L ⊆ K i := by
    rintro x ⟨y,_,rfl⟩
    exact y.property
  have hLcompact : IsCompact L := (F i).isClosed.isCompact.image continuous_subtype_val
  have hAi (n : ℕ) : e i '' (E n i : Set (K i)) = A i n := by
    change e i '' (e i ⁻¹' A i n) = _
    rw [image_preimage_eq_inter_range,Subtype.range_coe,inter_eq_left.mpr (hAK _ _)]
  have hCoord : Tendsto (fun n => E (θ n) i) atTop (𝓝 (F i)) :=
    (continuous_apply i).continuousAt.tendsto.comp hLim
  have hConst : Tendsto (fun _ : ℕ => F i) atTop (𝓝 (F i)) := tendsto_const_nhds
  have hRaw : Tendsto (fun n => edist (E (θ n) i) (F i)) atTop (𝓝 0) := by
    simpa only [edist_self] using hCoord.edist hConst
  have hE : Tendsto (fun n => hausdorffEdist (A i (θ n)) L) atTop (𝓝 0) := by
    refine hRaw.congr' (.of_forall fun n => ?_)
    change hausdorffEdist (E (θ n) i : Set (K i)) (F i : Set (K i)) = hausdorffEdist (A i (θ n)) L
    rw [← hAi (θ n)]
    exact (hausdorffEdist_image isometry_subtype_coe).symm
  have hNear : ∀ᶠ n in atTop, hausdorffEdist (A i (θ n)) L ≠ ⊤ :=
    (hE.eventually (Iio_mem_nhds (zero_lt_one : (0 : ℝ≥0∞) < 1))).mono
      fun n h => by
        change hausdorffEdist (A i (θ n)) L < 1 at h
        exact ne_of_lt (h.trans ENNReal.one_lt_top)
  rcases L.eq_empty_or_nonempty with hEmpty | hL
  · exact Or.inl (hNear.mono fun _ h => ((empty_or_nonempty_of_hausdorffEdist_ne_top h).resolve_right
      fun h' => h'.2.ne_empty hEmpty).1)
  · let L' : NonemptyCompacts X := ⟨⟨L,hLcompact⟩,hL⟩
    let B (n : ℕ) : NonemptyCompacts X := if h : (A i (θ n)).Nonempty then
      ⟨⟨A i (θ n),hA i (θ n)⟩,h⟩ else L'
    have hB : ∀ᶠ n in atTop, (B n : Set X) = A i (θ n) := hNear.mono fun n h => by
      have hSym : hausdorffEdist L (A i (θ n)) ≠ ⊤ := by
        rwa [hausdorffEdist_comm]
      have hN := nonempty_of_hausdorffEdist_ne_top hL hSym
      simp only [B,dif_pos hN]
      rfl
    refine Or.inr ⟨B,L',hB,hLsubset,?_⟩
    have hDist : Tendsto (fun n => hausdorffDist (A i (θ n)) L) atTop (𝓝 0) := by
      simpa only [hausdorffDist,Function.comp_def,ENNReal.toReal_zero] using
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hE
    exact hDist.congr' (hB.mono fun n hn => by
      change hausdorffDist (A i (θ n)) L = hausdorffDist (B n : Set X) L
      rw [hn])

end FixedMass
