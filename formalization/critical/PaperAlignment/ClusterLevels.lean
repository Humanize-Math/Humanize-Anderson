import Critical.JointCloudCost

/-! Appendix T, count the entire scheduled list at once. A net on
the finest scale suffices even for levels separated by many steps. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Alarm
open scoped FixedMass Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 440000
set_option synthInstance.maxHeartbeats 95000

variable {β N τ H : ℝ} {s : Setup β}
open Classical

namespace Cloud
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsFiniteMeasure μ]
  {R A E : ℝ} (r : Mesh s N τ)
  (Y : ∀ j, Fin (r.tiles j).n → Set Z) (J : ℕ)

def PointCount (R : ℝ) (J : ℕ) (z : Z) :=
  ∀ x : UnitTorus, ∃ t : Finset ℕ, t.card ≤ J ∧ ∀ j < r.k, ∀ u,
    dist x ((r.tiles j).center u) ≤ R*Real.sqrt (r.t (j+1)) → z ∈ Y j u → j ∈ t

theorem point_count (hr : 0 < R) (hE : 0 ≤ E) (ha : 0 ≤ A)
    (hc : ∀ j < r.k, ((r.tiles j).n:ℝ) ≤ A)
    (hp : ∀ (u : ∀ j, Fin (r.tiles j).n) (t : Finset ℕ), (∀ j ∈ t, j+1 < r.k) →
      J ≤ t.card → μ.real (simultaneous (fun j => Y j (u j)) t) ≤ E) :
    μ.real {z | ¬ PointCount r Y (R-2) (J+1) z} ≤
      (r.k:ℝ)*(A*(((r.k:ℝ)*(2*R+1)^4)^J*E)) := by
  by_cases hk : 0 < r.k
  swap
  · have hs : {z | ¬ PointCount r Y (R-2) (J+1) z} = ∅ := by
      exact Set.eq_empty_of_subset_empty fun _ hz => False.elim (hz (fun _ =>
        ⟨∅,by simp,fun j hj => False.elim (hk ((Nat.zero_le j).trans_lt hj))⟩))
    rw [hs,measureReal_empty]
    positivity
  let V (u : Fin (r.tiles 0).n) := neighborhood r R ((r.tiles 0).center u)
  let L (u : Fin (r.tiles 0).n) := liveLevels r (V u) Y (r.k-1)
  let event (u : Fin (r.tiles 0).n) := {z | J ≤ (L u z).card}
  have sub : {z | ¬ PointCount r Y (R-2) (J+1) z} ⊆ ⋃ u, event u := by
    intro z hz
    refine Classical.byContradiction fun he => hz ?_
    intro x
    let u := (r.tiles 0).label x
    have hu : (L u z).card ≤ J :=
      (lt_of_not_ge (fun h => he (Set.mem_iUnion.mpr ⟨u,h⟩))).le
    refine ⟨Insert.insert (r.k-1) (L u z),(Finset.card_insert_le _ _).trans (Nat.add_le_add_right hu _),?_⟩
    intro j hj i hi hy
    by_cases hj' : j = r.k-1
    · exact Finset.mem_insert.mpr (Or.inl hj')
    refine Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega),i,?_,hy⟩))
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,Metric.mem_ball.mpr ?_⟩
    have hh := ((r.tiles 0).near x).trans
      (Real.sqrt_le_sqrt (r.increasing (by omega : 0+1 ≤ j+1) hj))
    rw [dist_comm] at hh
    exact (dist_triangle _ x _).trans_lt ((add_le_add hh hi).trans_lt
      (by linarith only [Real.sqrt_pos.mpr (r.pos (j+1))]))
  have cost (u) : μ.real (event u) ≤ ((r.k:ℝ)*(2*R+1)^4)^J*E := by
    have count (j) (hj : j < r.k-1) : ((V u j).card:ℝ) ≤ (2*R+1)^4 := by
      have hh := (r.tiles j).overlap (Real.sqrt_pos.mpr (r.pos _))
        (Real.sqrt_le_one.mpr (r.unit _ (by omega : j+1 ≤ r.k))) hr ((r.tiles 0).center u)
      simp only [Set.indicator,Finset.sum_boole] at hh
      exact hh
    refine (price_union r _ Y (r.k-1) J hE count (fun v t ht =>
      hp v t (fun j hj => by have := ht j hj; omega))).trans ?_
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (by positivity)) J) hE
  refine (measureReal_mono sub).trans ((measureReal_iUnion_fintype_le _).trans
    ((Finset.sum_le_sum (fun u _ => cost u)).trans ?_))
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (hc _ hk) (by positivity)).trans
    (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hk))

end Cloud

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {L B γ κ : ℝ} {q : Plan β}
  (m : Method q.setup)
theorem all_levels_rare (prof : m.Profiles) (hl : 0 ≤ L) (hb : 0 < B) (hH : 0 ≤ H)
    (hκ : 0 < κ) (hγ : 0 < γ) :
    ∃ J : ℕ, 0 < J ∧ ∀ d : ℕ, ∀ᶠ N : ℝ in atTop,
    ∀ {i : Cutoff} {c x : ℝ} {G : KineticMatrix} (hG : matrixCube G (1/8))
      (hn : 0 < (⌊i.length⌋₊:ℝ)) (r : Mesh q.setup N (micro L B i)),
      let p := physical W φ m L B N i c x hG hn r
      p.Origin W φ L B →
      (∀ j < r.k, p.trusted (supply P) j) →
      m.SmallInput W φ i r hn hG c κ γ (H+10) →
      (supply P).real {z | ¬ Cloud.PointCount r
        (m.active W φ i r B c (matrixKinetic G hG) (matrixHeat G hG) hn)
        (i.length^d-2) J z} ≤ Real.exp (-H*N) := by
  obtain ⟨J,hJ,h⟩ := m.list_price W φ prof hl hb H hκ hγ
  refine ⟨J+1,by omega,fun d => ?_⟩
  filter_upwards [h,Cloud.cost q.setup hH J d,eventually_ge_atTop (1:ℝ)] with N hN hc h₁
  intro i c x G hG hn r p hp ht hs
  have hi : N ≤ i.length := hp.start.low
  have hL := i.length_pos
  have hcount (j) (hj : j < r.k) : ((r.tiles j).n:ℝ) ≤ Real.exp (5*i.length) :=
    cell_count r j hj hl hb hi (zero_le_one.trans h₁) hp.start.offset q.setup.short
  let Y := m.active W φ i r B c (matrixKinetic G hG) (matrixHeat G hG) hn
  exact (Cloud.point_count r Y J (by positivity : 0 < i.length^d)
    (Real.exp_pos (-(H+9)*i.length)).le (Real.exp_pos _).le hcount
    (hN hG hn r hp ht hs)).trans (hc r i.length hi)

end Critical.Shield.Method
