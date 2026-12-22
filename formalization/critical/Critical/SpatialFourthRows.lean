import Critical.SpatialFourthThin

/-! Simultaneous same-scale counts. Each count is taken around
a cell of the next larger radius. These cells exhaust all centers
with only a constant loss in the radius, and every count concerns
strictly earlier alarms. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Alarm
open scoped FixedMass ContinuousMap InnerProductSpace
open Classical
local instance spatialFourthRowsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 95000

variable {β N τ R K : ℝ} {s : Setup β}
  (r : Mesh s N τ) (F : ℕ → C(UnitTorus,ℝ))

def ThinPrefix (k : ℕ) (R K : ℝ) : Prop :=
  ∀ j, j+1 < k → ∀ u, ((rowCells r F R j u).card:ℝ) ≤ K

theorem ThinPrefix.local {D : ℝ} {k : ℕ} (hk : k ≤ r.k) (h : ThinPrefix r F k R K) (hr : D+2 ≤ R)
    {j : ℕ} (hj : j+1 < k) :
    (r.tiles j).localCount (markedCell r F j) D K := by
  let w := Real.sqrt (r.t (j+1))
  have hw : 0 < w := Real.sqrt_pos.mpr (r.pos _)
  have he : Real.sqrt (r.t (j+1+1)) ≤ 2*w := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, (r.step _ (hj.trans_le hk)).2.trans ?_⟩
    unfold w
    rw [mul_pow,Real.sq_sqrt (r.pos _).le]
    exact mul_le_mul_of_nonneg_right (by linarith only [s.small,s.step]) (r.pos _).le
  intro x
  let u := (r.tiles (j+1)).label x
  refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) (h j hj u)
  intro i hi
  obtain ⟨hi',ha⟩ := ((r.tiles j).litNear_iff _ _ _ _).mp hi
  refine ((r.tiles j).litNear_iff _ _ _ _).mpr ⟨?_,ha⟩
  have hd := ((r.tiles (j+1)).near x).trans he
  rw [dist_comm] at hd
  refine (dist_triangle _ x _).trans_lt ((add_lt_add_of_le_of_lt hd hi').trans_le ?_)
  change 2*w + D*w ≤ R*w
  linarith only [mul_le_mul_of_nonneg_right hr hw.le]

theorem thin_union {Z : Type} [MeasurableSpace Z] {k : ℕ} (hk : k ≤ r.k) (μ : Measure Z) [IsFiniteMeasure μ]
    (H : Z → ℕ → C(UnitTorus,ℝ)) {A E : ℝ} (ha : 0 ≤ A) (he : 0 ≤ E)
    (hc : ∀ j < r.k, ((r.tiles j).n:ℝ) ≤ A)
    (hh : ∀ j, j+1 < k → ∀ u, μ.real
      {z | K < ((rowCells r (H z) R j u).card:ℝ)} ≤ E) :
    μ.real {z | ¬ ThinPrefix r (H z) k R K} ≤ (r.k:ℝ)*(A*E) := by
  let I := Finset.range r.k
  let event (j : ℕ) := {z | j+1 < k ∧ ∃ u,
    K < ((rowCells r (H z) R j u).card:ℝ)}
  have hs : {z | ¬ ThinPrefix r (H z) k R K} ⊆ ⋃ j ∈ I, event j := by
    intro z hz
    change ¬ ∀ j, j+1 < k → ∀ u, ((rowCells r (H z) R j u).card:ℝ) ≤ K at hz
    push_neg at hz
    obtain ⟨j,hj,hz⟩ := hz
    exact Set.mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_of_succ_lt (hj.trans_le hk)),hj,hz⟩
  refine (measureReal_mono hs).trans ((measureReal_biUnion_finset_le I event).trans ?_)
  refine (Finset.sum_le_sum (g := fun _ => A*E) ?_).trans_eq ?_
  · intro j _
    by_cases hj : j+1 < k
    · have hsub : event j ⊆ ⋃ u, {z | K < ((rowCells r (H z) R j u).card:ℝ)} :=
        fun z hz => Set.mem_iUnion.mpr hz.2
      refine (measureReal_mono hsub).trans ((measureReal_iUnion_fintype_le _).trans
        ((Finset.sum_le_sum (fun u _ => hh j hj u)).trans ?_))
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hc _ (hj.trans_le hk)) he
    rw [show event j = ∅ from Set.eq_empty_of_subset_empty (fun _ hz => (hj hz.1).elim),
      measureReal_empty]
    positivity
  simp [I]


end Critical.Shield.Method
