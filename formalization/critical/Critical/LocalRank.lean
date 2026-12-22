import Critical.CubeAnchor

/-! The cutoff threshold precedes the choice of the measurable space.
In particular the underlying vector of fields may have length j + 2. -/
noncomputable section
namespace Critical.Cube
open PAM4D FixedMass MeasureTheory ShortTest Modes Seed Readout Filter
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 440000

private theorem reserve_uniform (K : ℝ) :
    ∀ᶠ n : ℝ in atTop, (n^24+1)*Real.exp (-(K+25)*n) ≤ Real.exp (-K*n) := by
  filter_upwards [eventually_ge_atTop (1:ℝ)] with n hn
  have hp := zero_le_one.trans hn
  have he : n^24 ≤ Real.exp (24*n) := by
    refine (pow_le_pow_left₀ hp ((le_add_of_nonneg_right zero_le_one).trans
      (Real.add_one_le_exp n)) 24).trans_eq ?_
    rw [← Real.exp_nat_mul]; norm_num
  have ht := (one_le_pow₀ hn (n := 24))
  have hh : 2 ≤ Real.exp n := by linarith only [hn,Real.add_one_le_exp n]
  refine (mul_le_mul_of_nonneg_right ((show n^24+1 ≤ 2*n^24 by linarith only [ht]).trans
    (mul_le_mul hh he (by positivity) (Real.exp_pos _).le)) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add,← Real.exp_add]
  congr 1
  ring

theorem uniform_jump_rank (M K : ℝ) (hM : 0 ≤ M) :
    ∀ᶠ n : ℝ in atTop, ∀ {Z : Type} [MeasurableSpace Z] {p : ℕ} (l : CutLayer Z p) (b : CellsData Z p), l.M = M →
      l.K = b.K → l.σ = l.t/n^2 →
      Real.exp (-3*n) ≤ Real.sqrt l.t → l.t ≤ 1 →
      (∀ x y, dist x y ≤ Real.sqrt l.t/20 → l.χ (x,y) = 1) →
      ∀ (i : Fin p) (z : UnitTorus), (∀ y, b.label y = i → dist y z ≤ Real.sqrt l.t) →
        ∀ x ω, Nonempty (RankCost (nuc (jump l x i ω)) (n^24) ‖jump l x i ω‖ (Real.exp (-K*n))) := by
  filter_upwards [insertion_rank 1 M (K+25) zero_le_one hM,reserve_uniform K,eventually_ge_atTop (1:ℝ)]
    with n hi he hn
  intro Z mZ p l b hA hB hσ hl hu hc i z hz x ω
  have hw := Real.sqrt_nonneg l.t
  have ht := Real.sq_sqrt l.time.le
  obtain ⟨e⟩ := hi (Real.sqrt l.t) hl (Real.sqrt_le_one.mpr hu) l.pos
    (by rw [ht]; exact hσ) l.measurable l.range hc
    (restricts b i ω hz) hw
    (le_mul_of_one_le_left hw (by rw [one_mul]; exact one_le_pow₀ hn))
  rw [ht,← hA] at e
  have hf : Nonempty (Trace ((l.sample (Function.update x i false)).V ω -
      (l.sample (Function.update x i true)).V ω) (n^24) (Real.exp (-(K+25)*n))) := by
    rw [← neg_sub,insertion b i ω l hB x]
    exact e.neg
  exact damped (l.sample (Function.update x i true)) (l.sample (Function.update x i false))
    rfl ω hf.some le_rfl he

variable {β : ℝ} (s : Setup β)

theorem uniform_grid_rank {L B : ℝ} (hl : 0 ≤ L) (hb : 0 < B) (K : ℝ) :
    ∀ᶠ N : ℝ in atTop, ∀ i : Cutoff, N ≤ i.length →
      ∀ (hn : 0 < (⌊i.length⌋₊:ℝ)) (r : Mesh s N (micro L B i)) (j : ℕ), j < r.k →
      ∀ {Z : Type} [MeasurableSpace Z] (p : Paint Z) (d : Sample Z) x (a : Fin (r.tiles j).n) ω,
        let l := (p.flow r hn).layer d j
        let n : ℝ := ⌊i.length⌋₊
        Nonempty (RankCost (nuc (jump l x a ω)) (n^24) ‖jump l x a ω‖ (Real.exp (-K*n))) := by
  obtain ⟨T,ht⟩ := eventually_atTop.mp (uniform_jump_rank s.M K s.nonneg)
  filter_upwards [eventually_ge_atTop (T+1),eventually_ge_atTop (8*(L+B+1)+3)] with N hN hN'
  intro i hi hn r j hj Z mZ p d x a ω l n
  have hh : N < n+1 := hi.trans_lt (Nat.lt_floor_add_one _)
  have hc : 8*(L+B+1)+2 ≤ n := by linarith only [hN',hh]
  have hw : Real.exp (-3*n) ≤ Real.sqrt (r.t (j+1)) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [sq,← Real.exp_add,show -3*n + -3*n = -6*n by ring]
    have hi' : i.length < n+1 := Nat.lt_floor_add_one _
    exact (micro_bottom hl hb hc (by linarith only [hc,hl,hb,hi'] : i.length ≤ 2*n)).trans
      (r.first (j+1) hj)
  refine ht n (by linarith only [hh,hN]) l ((p.masks r).cell j) rfl rfl rfl hw
    (r.unit (j+1) hj) (χ_inner (r.pos _)) a ((r.tiles j).center a) ?_ x ω
  intro y hy
  rw [← hy]
  exact (r.tiles j).near y

theorem uniform_anchor {L B : ℝ} (hl : 0 ≤ L) (hb : 0 < B) (K : ℝ) :
    ∀ᶠ N : ℝ in atTop, ∀ i : Cutoff, N ≤ i.length →
      ∀ (hn : 0 < (⌊i.length⌋₊:ℝ)) (r : Mesh s N (micro L B i)) (j : ℕ), j < r.k →
      ∀ {Z : Type} [MeasurableSpace Z] (p : ℝ → Paint Z) (d : ℝ → Sample Z) (x : ℝ → Cells.Mask (r.tiles j).n)
        (a : Fin (r.tiles j).n) (ω : ℝ → Z) (t h G : ℝ),
        let D := fun v => jump (((p v).flow r hn).layer (d v) j) (x v) a (ω v)
        let n : ℝ := ⌊i.length⌋₊
        IntegrableOn (fun u => ‖D (t+u)‖) (Set.Ioc 0 h) →
        2/h * (n^24*(∫ u in Set.Ioc 0 h, ‖D (t+u)‖) + h*Real.exp (-K*n)) ≤ G →
        Nonempty (Anchor (fun v => nuc (D v)) t h G) := by
  filter_upwards [uniform_grid_rank s hl hb K] with N hN
  intro i hi hn r j hj Z mZ p d x a ω t h G D n hD hG
  refine ⟨⟨n^24,fun u => ‖D (t+u)‖,Real.exp (-K*n),hD,?_,hG⟩⟩
  exact ae_of_all _ fun u =>
    hN i hi hn r j hj (p (t+u)) (d (t+u)) (x (t+u)) a (ω (t+u))

end Critical.Cube


