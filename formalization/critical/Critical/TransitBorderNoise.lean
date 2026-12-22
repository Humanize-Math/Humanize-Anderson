import Critical.TransitBorderGrid

noncomputable section
namespace Critical.Shield.Method.Vary.Border
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open Critical.Collar
open scoped FixedMass NNReal InnerProductSpace
local instance transitBorderNoiseInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 740000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) (i ι : Cutoff)
  {β N n L B : ℝ} {q : Plan β}
  (m : Method q.setup) (r : Mesh q.setup N (micro L B ι))
  (c : ℝ) (hn : 0 < n)
  (j : ℕ) (t : Fin (r.tiles j).n) {p₀ : ℝ} (hp : p₀ ∈ Set.Icc (0:ℝ) 1)
  {G : KineticMatrix} (hG : matrixCube G (1/8))


/-- The extra gaussian coordinates still use the short end of the grid.
The bare field in the input, in contrast, is sampled at i. -/
theorem noise (L B : ℝ) :
    ∀ᶠ N in atTop, ∀ i ι : Cutoff, N = (⌊ι.length⌋₊:ℝ)+1 →
      ∀ (r : Mesh q.setup N (micro L B ι)) (j : ℕ), j < r.k →
      Facts m φ N i ι ⌊ι.length⌋₊ L B →
      (supply P).real (m.data W φ i r j ⁻¹' noiseLoss r j ⌊ι.length⌋₊) ≤ Real.exp (-180*N) := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp
    (aux_tail m.d.φ W q.setup.beta (show (0:ℝ) < 1/32 by norm_num) 362)
  filter_upwards [eventually_ge_atTop (T+1)] with N hN i ι he r j hj hg
  let n : ℝ := ⌊ι.length⌋₊
  let w (k : ℕ) := Real.sqrt (r.t (k+1))
  have hf : MeasurePreserving Prod.fst (supply P) (Seed.product P : Measure (ℕ → Ω)) := by
    refine ⟨measurable_fst,?_⟩
    change ((Seed.product P : Measure (ℕ → Ω)).prod (gaussianReal 0 1)).map Prod.fst = _
    rw [Measure.map_fst_prod,measure_univ,one_smul]
  have htail (k : Fin (j+1)) :
      (supply P).real (m.data W φ i r j ⁻¹' {u | 1/32 < ‖jitter r j n k u‖}) ≤
        Real.exp (-181*N) := by
    have hk : k.val+1 ≤ r.k := (Nat.succ_le_succ (Nat.lt_succ_iff.mp k.isLt)).trans hj
    have hl' : Real.exp (-3*n) ≤ w k := by
      apply Real.le_sqrt_of_sq_le
      rw [sq,← Real.exp_add,show -3*n + -3*n = -6*n by ring]
      exact (Real.exp_le_exp.mpr (by linarith only [hg.first] : -6*n ≤ -5*n)).trans
        (by linarith only [hg.floor,r.first (k.val+1) hk,r.pos (k.val+1)])
    have hu' : w k ≤ Real.exp (-β*n) := by
      refine Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le,?_⟩
      rw [sq,← Real.exp_add,show -β*n + -β*n = -2*β*n by ring]
      exact (r.last _ hk).trans (Real.exp_le_exp.mpr (by nlinarith only [he,q.beta]))
    let D := {x | 1/32 < ‖aux m.d.φ W k n (w k) x‖}
    letI : MeasurableSpace C(UnitTorus, ℝ) := borel _
    letI : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
    have hd : MeasurableSet D := measurableSet_lt measurable_const
      (aux_measurable m.d.φ W k n (w k)).norm
    have heq : m.data W φ i r j ⁻¹' {u | 1/32 < ‖jitter r j n k u‖} = Prod.fst ⁻¹' D := by
      ext z
      simp only [Set.mem_preimage,Set.mem_setOf_eq,m.jitter_data W φ i r j
        (Nat.lt_succ_iff.mp k.isLt)]
      rfl
    rw [heq,hf.measureReal_preimage hd.nullMeasurableSet]
    refine (hT n (by linarith only [hN,he]) ι (Nat.floor_le ι.length_pos.le)
      (by linarith only [hg.first,Nat.lt_floor_add_one ι.length]) k (w k) hl' hu').trans ?_
    exact Real.exp_le_exp.mpr (by linarith only [hg.low])
  have hk : ((j+1:ℕ):ℝ) ≤ Real.exp N := by
    refine (Nat.cast_le.mpr hj).trans (r.count.trans ?_)
    rw [← div_le_one (Real.exp_pos _),div_eq_mul_inv,← Real.exp_neg]
    exact hg.good.1.2.2.2
  rw [noiseLoss,Set.preimage_iUnion]
  refine (measureReal_iUnion_fintype_le _).trans ?_
  refine (Finset.sum_le_sum (s := Finset.univ) (fun k _ => htail k)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hk (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add,show N + -181*N = -180*N by ring]



end Critical.Shield.Method.Vary.Border
