import Critical.TransitBorderGrid

noncomputable section
namespace Critical.Shield.Method.Vary.Border
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open Critical.Collar
open scoped FixedMass NNReal InnerProductSpace
local instance transitBorderRankInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 740000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) (i ι : Cutoff)
  {β N n L B : ℝ} {q : Plan β}
  (m : Method q.setup) (r : Mesh q.setup N (micro L B ι))
  (c : ℝ) (hn : 0 < n)
  (j : ℕ) (t : Fin (r.tiles j).n) {p₀ : ℝ} (hp : p₀ ∈ Set.Icc (0:ℝ) 1)
  {G : KineticMatrix} (hG : matrixCube G (1/8))


open Cube

/-- The uniform Fourier rank estimate depends on the integer and the
first heat time, not on the length at which the tape is sampled. -/
theorem rank (L B K : ℝ) :
    ∀ᶠ N in atTop, ∀ (i ι : Cutoff) {n : ℝ} (hn : 0 < n)
      (r : Mesh q.setup N (micro L B ι)) (j : ℕ), j < r.k →
      Facts m φ N i ι n L B →
      ∀ {Z : Type} [MeasurableSpace Z] (p : Paint Z) (d : Sample Z) x (t : Fin (r.tiles j).n) ω,
        let l := (p.flow r hn).layer d j
        Nonempty (RankCost (nuc (jump l x t ω)) (n^24) ‖jump l x t ω‖ (Real.exp (-K*n))) := by
  obtain ⟨T,ht⟩ := eventually_atTop.mp (uniform_jump_rank q.setup.M K q.setup.nonneg)
  filter_upwards [eventually_ge_atTop (2*T)] with N hN i ι n hn r j hj hg Z mZ p d x t ω l
  have hw : Real.exp (-3*n) ≤ Real.sqrt (r.t (j+1)) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [sq,← Real.exp_add,show -3*n + -3*n = -6*n by ring]
    exact (Real.exp_le_exp.mpr (by linarith only [hn] : -6*n ≤ -5*n)).trans
      (by linarith only [hg.floor,r.first (j+1) hj,r.pos (j+1)])
  refine ht n (by linarith only [hg.low,hN]) l ((p.masks r).cell j) rfl rfl rfl hw
    (r.unit (j+1) hj) (χ_inner (r.pos _)) t ((r.tiles j).center t) ?_ x ω
  intro y hy
  rw [← hy]
  exact (r.tiles j).near y

theorem jump_cost (L B : ℝ) :
    ∀ᶠ N in atTop, ∀ (i ι : Cutoff) {n : ℝ} (hn : 0 < n)
      (r : Mesh q.setup N (micro L B ι)) (j : ℕ), j < r.k →
      Facts m φ N i ι n L B →
      ∀ (c : ℝ) (d : Kinetic) (a : RealAxis.HeatSymbol) (t : Fin (r.tiles j).n) z,
      m.jumpCost i r B c d a hn j t z ∈ Set.Icc (0:ℝ) (n^24*2+1) := by
  filter_upwards [rank φ m L B 0] with N h i ι n hn r j hj hg c d a t z
  let p := (m.replay r a j n).paint r hn (base i B c d j)
  let l := m.staged i r B c d a hn j j
  obtain ⟨q⟩ := h i ι hn r j hj hg p (base i B c d j) z.1 t z.2.1
  have he : ‖Cube.jump l z.1 t z.2.1‖ ≤ 2 := by
    unfold Cube.jump
    exact (norm_sub_le _ _).trans ((add_le_add
      ((l.sample _).damped_norm _) ((l.sample _).damped_norm _)).trans_eq (by norm_num))
  exact ⟨(m.jumpCost_bound i r B c d a hn j t z).1,q.bound.trans
    (add_le_add (mul_le_mul_of_nonneg_left he (by positivity)) (by simp))⟩

end Critical.Shield.Method.Vary.Border
