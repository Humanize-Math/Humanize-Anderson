import Critical.JointCloudCost

/-! Local exclusions sufficient for the mass comparison. All
same-scale counts and all lists of comparable scales follow from
these single-ball inputs and the preceding alarm induction. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Alarm
open scoped FixedMass Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 480000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N L B c R γ H κ ξ : ℝ} {q : Plan β}
  (m : Method q.setup) (i : Cutoff) (b : Mesh q.setup N (micro L B i))
  (hn : 0 < (⌊i.length⌋₊:ℝ)) {G : KineticMatrix} (hG : matrixCube G (1/8))

def localFault (c : ℝ) (f j : ℕ) (u : Fin (b.tiles j).n) : Set (Space Ω) :=
  let t := b.t (j+1)
  let w := Real.sqrt t
  let a := matrixHeat G hG
  let Q := (m.live W φ i b B c (matrixKinetic G hG) a hn j).start
  let n : ℝ := ⌊i.length⌋₊
  let c₀ := sensorRef q.setup a
  {z | ∃ y, dist y ((b.tiles j).center u) ≤ w ∧
    ((Screen.rayleigh c₀ (Screen.form (Q.A z)) t (testing (m.width.B*w) y) < 6*(10*q.setup.δ) ∧
       (m.probes w).run Q c₀ t (m.C*n*w) z y < 2*m.H) ∨
      ∃ l, i.length^f*(t/(10*q.setup.δ))^2 <
        fourth (resolved (Local.op c₀ (Q.A z) t) ((m.probes w).p l y)))}

def LocalInputs (c κ γ : ℝ) (f : ℕ) : Prop :=
  m.SmallInput W φ i b hn hG c κ γ (|m.badRate|+12) ∧
  ∀ j < b.k, ∀ u, (supply P).real (m.localFault W φ i b hn hG c f j u) ≤
    Real.exp (-(|m.badRate|+12)*i.length)

def anyFault (c : ℝ) (f : ℕ) :=
  ⋃ j ∈ Finset.range b.k, ⋃ u, m.localFault W φ i b hn hG c f j u

theorem all_good (J f : ℕ) {z : Space Ω}
    (hc : m.cloud b (m.masksAt W φ i b (matrixKinetic G hG) (matrixHeat G hG) hn c z)
      ⌊i.length⌋₊ (spread i J f) J)
    (hf : z ∉ m.anyFault W φ i b hn hG c f) :
    m.goodLayers W φ i b hn hG c J f z := by
  refine ⟨hc,?_⟩
  intro j hj
  have he (y : UnitTorus) :
      z ∉ m.localFault W φ i b hn hG c f j ((b.tiles j).label y) :=
    fun h => hf (Set.mem_iUnion₂.mpr ⟨j,Finset.mem_range.mpr hj,Set.mem_iUnion.mpr ⟨_,h⟩⟩)
  constructor
  · intro y
    by_contra! h
    exact he y ⟨y,(b.tiles j).near _,Or.inl h⟩
  · intro y l
    exact le_of_not_gt fun h => he y ⟨y,(b.tiles j).near _,Or.inr ⟨l,h⟩⟩

theorem fault_price {f : ℕ} (h : m.LocalInputs W φ i b hn hG c κ γ f)
    (hl : 0 ≤ L) (hb : 0 < B) (hi : N ≤ i.length) (hN : 0 ≤ N)
    (ht : 1 + Real.log (8*(L+B+1))/2 ≤ β*N/20)
    (hk : (b.k:ℝ) ≤ Real.exp (5*i.length)) :
    (supply P).real (m.anyFault W φ i b hn hG c f) ≤
      Real.exp (-(|m.badRate|+2)*N) := by
  let A := Real.exp (5*i.length)
  let E := Real.exp (-(|m.badRate|+12)*i.length)
  have he : 0 ≤ E := (Real.exp_pos _).le
  have ha : 0 ≤ A := (Real.exp_pos _).le
  have hh (j) (hj : j ∈ Finset.range b.k) :
      (supply P).real (⋃ u, m.localFault W φ i b hn hG c f j u) ≤ A*E := by
    have hj' := Finset.mem_range.mp hj
    refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum
      (fun u _ => h.2 j hj' u)).trans ?_)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (cell_count b j hj' hl hb hi hN ht q.setup.short) he
  refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum hh).trans ?_)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hk (mul_nonneg ha he)).trans ?_
  unfold A E
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ |m.badRate|+2)]

theorem exclusions (prof : m.Profiles) (hl : 0 ≤ L) (hb : 0 < B)
    (hκ : 0 < κ) (hγ : 0 < γ) :
    ∃ J : ℕ, 0 < J ∧ ∀ f : ℕ, ∀ᶠ N : ℝ in atTop,
    ∀ {i : Cutoff} {c x : ℝ} {G : KineticMatrix} (hG : matrixCube G (1/8))
      (hn : 0 < (⌊i.length⌋₊:ℝ)) (r : Mesh q.setup N (micro L B i)),
      let p := physical W φ m L B N i c x hG hn r
      p.Origin W φ L B →
      (∀ j < r.k, p.trusted (supply P) j) →
      m.LocalInputs W φ i r hn hG c κ γ f →
      m.fewBad W φ i r hn hG c J f := by
  obtain ⟨J,hJ,h⟩ := m.cloud_rare W φ prof hl hb (by positivity : 0 ≤ |m.badRate|+2) hκ hγ
  refine ⟨J,hJ,fun f => ?_⟩
  filter_upwards [h f,eventually_ge_atTop (1:ℝ),eventually_ge_atTop |q.setup.loss.K|]
    with N hc hN hd
  intro i c x G hG hn r p hp ht hs
  have hi : N ≤ i.length := hp.start.low
  have hN' := zero_le_one.trans hN
  have hk : (r.k:ℝ) ≤ Real.exp (5*i.length) := by
    refine r.count.trans ((mul_le_mul (le_abs_self _) hi hN' (abs_nonneg _)).trans ?_)
    have hl := i.length_pos
    have he := mul_le_mul_of_nonneg_right (hd.trans hi) hl.le
    have hz := Real.add_one_le_exp (5*i.length/2)
    rw [show 5*i.length = 5*i.length/2+5*i.length/2 by ring,Real.exp_add]
    exact he.trans (mul_self_le_mul_self hl.le (by linarith only [hz,hl]))
  have hsmall : m.SmallInput W φ i r hn hG c κ γ (|m.badRate|+2+10) := by
    rw [show |m.badRate|+2+10 = |m.badRate|+12 by ring]
    exact hs.1
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add (hc hG hn r hp ht hsmall)
      (m.fault_price W φ i r hn hG hs hl hb hi hN' hp.start.offset hk)).trans ?_))
  · intro z hz
    by_cases h : z ∈ m.anyFault W φ i r hn hG c f
    · exact Or.inr h
    exact Or.inl fun h' => hz (m.all_good W φ i r hn hG J f h' h)
  rw [← two_mul]
  refine (mul_le_mul_of_nonneg_right (show 2 ≤ Real.exp N by
    linarith only [Real.add_one_le_exp N,hN]) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right (le_abs_self m.badRate) hN']

end Critical.Shield.Method
