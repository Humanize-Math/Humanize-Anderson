import Critical.CubeJump

/-! The finite-rank field of a good-anchor estimate follows uniformly
for every choice of displaced samples and of the other Bernoulli labels.
It remains to estimate only the displacement average of the operator norm. -/
noncomputable section
namespace Critical.Cube
open PAM4D FixedMass MeasureTheory ShortTest Modes Seed Readout Filter
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 440000

variable {Z : Type} [MeasurableSpace Z] {β : ℝ} (s : Setup β)

theorem grid_rank {L B : ℝ} (hl : 0 ≤ L) (hb : 0 < B) (K : ℝ) :
    ∀ᶠ N : ℝ in atTop, ∀ i : Cutoff, N ≤ i.length →
      ∀ (hn : 0 < (⌊i.length⌋₊:ℝ)) (r : Mesh s N (micro L B i)) (j : ℕ), j < r.k →
      ∀ (p : Paint Z) (d : Sample Z) x (a : Fin (r.tiles j).n) ω,
        let l := (p.flow r hn).layer d j
        let n : ℝ := ⌊i.length⌋₊
        Nonempty (RankCost (nuc (jump l x a ω)) (n^24) ‖jump l x a ω‖ (Real.exp (-K*n))) := by
  obtain ⟨T,ht⟩ := eventually_atTop.mp (jump_rank (Z := Z) s.M K s.nonneg)
  filter_upwards [eventually_ge_atTop (T+1),eventually_ge_atTop (8*(L+B+1)+3)] with N hN hN'
  intro i hi hn r j hj p d x a ω l n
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

theorem anchor {L B : ℝ} (hl : 0 ≤ L) (hb : 0 < B) (K : ℝ) :
    ∀ᶠ N : ℝ in atTop, ∀ i : Cutoff, N ≤ i.length →
      ∀ (hn : 0 < (⌊i.length⌋₊:ℝ)) (r : Mesh s N (micro L B i)) (j : ℕ), j < r.k →
      ∀ (p : ℝ → Paint Z) (d : ℝ → Sample Z) (x : ℝ → Cells.Mask (r.tiles j).n)
        (a : Fin (r.tiles j).n) (ω : ℝ → Z) (t h G : ℝ),
        let D := fun v => jump (((p v).flow r hn).layer (d v) j) (x v) a (ω v)
        let n : ℝ := ⌊i.length⌋₊
        IntegrableOn (fun u => ‖D (t+u)‖) (Set.Ioc 0 h) →
        2/h * (n^24*(∫ u in Set.Ioc 0 h, ‖D (t+u)‖) + h*Real.exp (-K*n)) ≤ G →
        Nonempty (Anchor (fun v => nuc (D v)) t h G) := by
  filter_upwards [grid_rank (Z := Z) s hl hb K] with N hN
  intro i hi hn r j hj p d x a ω t h G D n hD hG
  refine ⟨⟨n^24,fun u => ‖D (t+u)‖,Real.exp (-K*n),hD,?_,hG⟩⟩
  exact ae_of_all _ fun u =>
    hN i hi hn r j hj (p (t+u)) (d (t+u)) (x (t+u)) a (ω (t+u))

end Critical.Cube
