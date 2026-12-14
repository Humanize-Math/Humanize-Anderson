import FixedMass.PhysicalCoarseBoxWeights

/-! The geometric inputs of the literal core/strip MGF, supplied by
the finite periodic mesh. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

abbrev CoarseBoxIndex (n : ℕ) := Fin 4 → Fin n
abbrev CoarseCoreIndex (m s : ℕ) := {i : CoarseBoxIndex m // screeningBoxInterior m s i}
abbrev CoarseStripIndex (m s : ℕ) := {i : CoarseBoxIndex m // ¬screeningBoxInterior m s i}
abbrev CoarseColour := Fin (9^4)
abbrev CoarseColouredBoxes {n : ℕ} (c : CoarseBoxIndex n → CoarseColour) (j : CoarseColour) :=
  {b : CoarseBoxIndex n // c b = j}
abbrev CoarseCoreStripBoxes {n : ℕ} (c : CoarseBoxIndex n → CoarseColour) :=
  CoarseBoxIndex n ⊕ Sigma (CoarseColouredBoxes c)

def CoarseCoreStripCells {n : ℕ} {c : CoarseBoxIndex n → CoarseColour} (m s : ℕ) :
    CoarseCoreStripBoxes c → Type
  | .inl _ => CoarseCoreIndex m s
  | .inr _ => CoarseStripIndex m s

instance {n : ℕ} {c : CoarseBoxIndex n → CoarseColour} (m s : ℕ) (b : CoarseCoreStripBoxes c) :
    Fintype (CoarseCoreStripCells m s b) := by cases b <;> unfold CoarseCoreStripCells <;> infer_instance

def coarseCoreStripBoxCellEquiv {n : ℕ} (c : CoarseBoxIndex n → CoarseColour) (m s : ℕ) :
    (Sigma fun b : CoarseCoreStripBoxes c ↦ CoarseCoreStripCells m s b) ≃ (CoarseBoxIndex n × CoarseBoxIndex m) where
  toFun
    | ⟨.inl b,i⟩ => (b,i.1)
    | ⟨.inr ⟨_,b⟩,i⟩ => (b.1,i.1)
  invFun p := if h : screeningBoxInterior m s p.2 then ⟨.inl p.1,⟨p.2,h⟩⟩
    else ⟨.inr ⟨c p.1,⟨p.1,rfl⟩⟩,⟨p.2,h⟩⟩
  left_inv := by
    rintro ⟨b,i⟩
    rcases b with b | ⟨j,⟨b,hb⟩⟩
    · exact dif_pos i.2
    · exact (dif_neg i.2).trans (by cases hb; rfl)
  right_inv := by
    rintro ⟨b,i⟩
    by_cases h : screeningBoxInterior m s i
    · simp only [dif_pos h]
    · simp only [dif_neg h]

def coarseCoreStripGridIndex {n : ℕ} (c : CoarseBoxIndex n → CoarseColour) (m s : ℕ) :
    (Sigma fun b : CoarseCoreStripBoxes c ↦ CoarseCoreStripCells m s b) ≃ CoarseBoxIndex (n*m) :=
  (coarseCoreStripBoxCellEquiv c m s).trans (unitCoarseBoxCellEquiv n m)

def unitCoarseCell {N : ℕ} (hN₀ : 0 < N) {r : ℝ} (hN : 1/(N : ℝ) ≤ r)
    (ψ : C(UnitTorus × UnitTorus, ℝ)) (u : CoarseBoxIndex N) (w : ℝ) (hw : 0 ≤ w)
    (hWeight : ∀ p : UnitTorus × UnitTorus, p.1 ∈ unitCoarseGridSource N u → ‖ψ p‖ ≤ w) :
    PhysicalCoarseCell r ψ where
  centre := unitCoarseGridCentre N u
  source := unitCoarseGridSource N u
  measurable_source := measurableSet_unitCoarseGridSource N u
  subset_ball := (unitCoarseGridSource_subset_ball hN₀ u).trans
    (Metric.closedBall_subset_closedBall (div_le_div_of_nonneg_right hN (by norm_num)))
  weight := w
  weight_nonneg := hw
  norm_test_le := hWeight

set_option maxHeartbeats 1500000 in
theorem exists_unitCoarseCoreStripCells {n m s : ℕ} (hn : 0 < n) (hm : 0 < m)
    {r M ε : ℝ} (hN : 1/((n*m : ℕ) : ℝ) ≤ r) (φ : UnitTorusMollifier)
    (hRegion₀ : 0 ≤ M+ε*φ.radius) (hRegion : M+ε*φ.radius ≤ (s : ℝ)/((n*m : ℕ) : ℝ))
    (hStrip : M+ε*φ.radius ≤ 1/(n : ℝ))
    (ψ : C(UnitTorus × UnitTorus, ℝ)) (w : CoarseBoxIndex (n*m) → ℝ) (hw : ∀ u, 0 ≤ w u)
    (hWeight : ∀ u (p : UnitTorus × UnitTorus), p.1 ∈ unitCoarseGridSource (n*m) u → ‖ψ p‖ ≤ w u) :
    ∃ c : CoarseBoxIndex n → CoarseColour,
      let idx := coarseCoreStripGridIndex c m s
      let cell := fun (b : CoarseCoreStripBoxes c) (i : CoarseCoreStripCells m s b) ↦
        unitCoarseCell (Nat.mul_pos hn hm) hN ψ (idx ⟨b,i⟩) (w (idx ⟨b,i⟩)) (hw _) (hWeight _)
      Pairwise (Disjoint on (fun u : Sigma fun b : CoarseCoreStripBoxes c ↦ CoarseCoreStripCells m s b ↦
        (cell u.1 u.2).source)) ∧
      (∀ x, ∃ u : Sigma fun b : CoarseCoreStripBoxes c ↦ CoarseCoreStripCells m s b, x ∈ (cell u.1 u.2).source) ∧
      let A (b : CoarseCoreStripBoxes c) := ⋃ i, (cell b i).retainedRegion M ε φ
      Pairwise (Disjoint on (fun b : CoarseBoxIndex n ↦ A (.inl b))) ∧
        ∀ j, Pairwise (Disjoint on (fun b : CoarseColouredBoxes c j ↦ A (.inr ⟨j,b⟩))) := by
  obtain ⟨c,hc⟩ := exists_unitCoarseBox_strip_colouring hn hm hStrip
  let idx := coarseCoreStripGridIndex c m s
  have hN₀ := Nat.mul_pos hn hm
  obtain ⟨hDis,hCover⟩ := unitCoarseGrid_partition hN₀
  refine ⟨c,?_,?_,?_,?_⟩
  · intro u v huv
    exact hDis (fun h ↦ huv (idx.injective h))
  · intro x
    obtain ⟨u,hu⟩ := hCover x
    exact ⟨idx.symm u, by change x ∈ unitCoarseGridSource _ (idx (idx.symm u)); simpa only [Equiv.apply_symm_apply] using hu⟩
  · intro u v huv
    apply (unitCoarseGrid_partition hn).1 huv |>.mono
    · intro x hx
      obtain ⟨i,hi⟩ := mem_iUnion.1 hx
      exact unitCoarseCore_retainedBall_subset_box hn hm u i.1 i.2 hRegion₀ hRegion hi
    · intro x hx
      obtain ⟨i,hi⟩ := mem_iUnion.1 hx
      exact unitCoarseCore_retainedBall_subset_box hn hm v i.1 i.2 hRegion₀ hRegion hi
  · intro j u v huv
    have huv' : u.1 ≠ v.1 := fun h ↦ huv (Subtype.ext h)
    refine (hc u.1 v.1 huv' (u.2.trans v.2.symm)).mono ?_ ?_
    · intro x hx
      obtain ⟨i,hi⟩ := mem_iUnion.1 hx
      exact mem_iUnion.2 ⟨i.1,hi⟩
    · intro x hx
      obtain ⟨i,hi⟩ := mem_iUnion.1 hx
      exact mem_iUnion.2 ⟨i.1,hi⟩

end FixedMass
