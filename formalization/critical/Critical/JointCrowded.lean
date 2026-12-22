import Critical.JointPacking
import Critical.NodeCount

/-! Simultaneous same-scale counts. Each count is taken around
a cell of the next larger radius. These cells exhaust all centers
with only a constant loss in the radius, and every count concerns
strictly earlier alarms. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Alarm
open scoped FixedMass ContinuousMap InnerProductSpace
open Classical
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 95000

variable {β N τ R K : ℝ} {s : Setup β}
  (r : Mesh s N τ) (F : ℕ → C(UnitTorus,ℝ))

def markedCell (j : ℕ) (u : Fin (r.tiles j).n) :=
  ∃ y, (r.tiles j).label y = u ∧ F j y ≠ 0

def rowCells (R : ℝ) (j : ℕ) (u : Fin (r.tiles (j+1)).n) :=
  (r.tiles j).litNear (markedCell r F j) ((r.tiles (j+1)).center u)
    (R*Real.sqrt (r.t (j+1)))

def uncrowded (R K : ℝ) : Prop :=
  ∀ j, j+1 < r.k → ∀ u, ((rowCells r F R j u).card:ℝ) ≤ K

theorem uncrowded.local {D : ℝ} (h : uncrowded r F R K) (hr : D+2 ≤ R)
    {j : ℕ} (hj : j+1 < r.k) :
    (r.tiles j).localCount (markedCell r F j) D K := by
  let w := Real.sqrt (r.t (j+1))
  have hw : 0 < w := Real.sqrt_pos.mpr (r.pos _)
  have he : Real.sqrt (r.t (j+1+1)) ≤ 2*w := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, (r.step _ hj).2.trans ?_⟩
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

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {L B c x : ℝ} {q : Plan β}
  (m : Method q.setup) (i : Cutoff) (b : Mesh q.setup N (micro L B i))
  (hn : 0 < (⌊i.length⌋₊:ℝ)) {G : KineticMatrix} (hG : matrixCube G (1/8))

def packed (c R K : ℝ) (z : Space Ω) : Prop :=
  uncrowded b (m.masksAt W φ i b (matrixKinetic G hG) (matrixHeat G hG) hn c z) R K

theorem uncrowded_union {Z : Type} [MeasurableSpace Z] (μ : Measure Z) [IsFiniteMeasure μ]
    (H : Z → ℕ → C(UnitTorus,ℝ)) {A E : ℝ} (ha : 0 ≤ A) (he : 0 ≤ E)
    (hc : ∀ j < r.k, ((r.tiles j).n:ℝ) ≤ A)
    (hh : ∀ j, j+1 < r.k → ∀ u, μ.real
      {z | K < ((rowCells r (H z) R j u).card:ℝ)} ≤ E) :
    μ.real {z | ¬ uncrowded r (H z) R K} ≤ (r.k:ℝ)*(A*E) := by
  let I := Finset.range r.k
  let event (j : ℕ) := {z | j+1 < r.k ∧ ∃ u,
    K < ((rowCells r (H z) R j u).card:ℝ)}
  have hs : {z | ¬ uncrowded r (H z) R K} ⊆ ⋃ j ∈ I, event j := by
    intro z hz
    change ¬ ∀ j, j+1 < r.k → ∀ u, ((rowCells r (H z) R j u).card:ℝ) ≤ K at hz
    push_neg at hz
    obtain ⟨j,hj,hz⟩ := hz
    exact Set.mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_of_succ_lt hj),hj,hz⟩
  refine (measureReal_mono hs).trans ((measureReal_biUnion_finset_le I event).trans ?_)
  refine (Finset.sum_le_sum (g := fun _ => A*E) ?_).trans_eq ?_
  · intro j _
    by_cases hj : j+1 < r.k
    · have hsub : event j ⊆ ⋃ u, {z | K < ((rowCells r (H z) R j u).card:ℝ)} :=
        fun z hz => Set.mem_iUnion.mpr hz.2
      refine (measureReal_mono hsub).trans ((measureReal_iUnion_fintype_le _).trans
        ((Finset.sum_le_sum (fun u _ => hh j hj u)).trans ?_))
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hc _ hj) he
    rw [show event j = ∅ from Set.eq_empty_of_subset_empty (fun _ hz => (hj hz.1).elim),
      measureReal_empty]
    positivity
  simp [I]

variable {scope : Course (Space Ω) m → Prop}

theorem packing_union (prof : m.Profiles) (hl : 0 ≤ L) (hb : 0 < B) :
    ∃ U : ℝ, 0 < U ∧ ∀ᶠ N : ℝ in atTop,
    ∀ {i : Cutoff} {c x : ℝ} {G : KineticMatrix} (hG : matrixCube G (1/8))
      (hn : 0 < (⌊i.length⌋₊:ℝ)) (b : Mesh q.setup N (micro L B i)),
      let p := physical W φ m L B N i c x hG hn b
      p.Origin W φ L B →
      (∀ j < b.k, p.trusted (supply P) j) →
      ∀ d k : ℕ, (supply P).real {z | ¬ m.packed W φ i b hn hG c (i.length^d)
        ((k:ℝ)*(2*(U+1)+1)^4) z} ≤ (b.k:ℝ)*(Real.exp (5*i.length)*
          ((3^4*i.length^(4*d))^k * Real.exp (-(β/2*k)*i.length))) := by
  obtain ⟨U,hu,h⟩ := region_price W φ m prof hl hb
  refine ⟨U,hu,?_⟩
  filter_upwards [h,eventually_ge_atTop (0:ℝ)] with N hN hN'
  intro i c x G hG hn b p hp ht d k
  have hs := hp.start
  have hcount (j) (hj : j < b.k) : ((b.tiles j).n:ℝ) ≤ Real.exp (5*i.length) :=
    cell_count b j hj hl hb hs.low hN' hs.offset q.setup.short
  let F := m.masksAt W φ i b (matrixKinetic G hG) (matrixHeat G hG) hn c
  have hi := i.length_pos
  refine uncrowded_union b (supply P) F (Real.exp_pos _).le (by positivity) hcount ?_
  intro j hj u
  let v : Visit (law P : Measure (Space Ω)) (fun _ : Course (Space Ω) m => True) :=
    ⟨p,trivial,j+1,hj,u,fun l hl => (ht l (hl.trans hj)).safe⟩
  have ht' : v.Trusted := fun l hl => ht l (hl.trans hj)
  have he := hN v rfl hp ht' j (Nat.lt_succ_self j) d k
  refine (measureReal_mono ?_).trans he
  intro z hz
  change (k:ℝ)*(2*(U+1)+1)^4 < ((v.lit W hp.regular d j z).card:ℝ)
  refine lt_of_lt_of_le hz (Nat.cast_le.mpr (Finset.card_le_card ?_))
  intro t ht
  obtain ⟨hnear,hmark⟩ := ((b.tiles j).litNear_iff _ _ _ _).mp ht
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hnear⟩,hmark⟩

end Critical.Shield.Method
