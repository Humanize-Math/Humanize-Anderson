import Critical.ShortRunQuiet

/-! A single measurable exceptional set for every mesh layer, including
the last insertion. The ball grows with each individual heat radius.
Neither the observation times nor any input vector occur in the event. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter Readout
open scoped FixedMass InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 370000

variable {β N τ n w : ℝ} {s : Setup β} {r : Mesh s N τ} {k l : ℕ}
    {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsFiniteMeasure μ]


def nearOrigin (r : Mesh s N τ) (p : Paint Z) (i : ℕ) :=
  {ω | ∃ u, dist (0:UnitTorus) ((r.tiles i).center u) ≤
    (48*(N^2)^2+2) * Real.sqrt (r.t (i+1)) ∧ ω ∈ ((p.masks r).cell i).event u}

def wideSpill (μ : Measure Z) (r : Mesh s N τ) (p : Paint Z) :=
  toMeasurable μ (⋃ i : Fin r.k, nearOrigin r p i)

omit [IsFiniteMeasure μ] in
theorem wideSpill_meas (p : Paint Z) : MeasurableSet (wideSpill μ r p) :=
  measurableSet_toMeasurable _ _

private theorem nearOrigin_bound (p : Paint Z) {i : ℕ} (hi : i < r.k)
    (ha : ∀ u, μ.real (((p.masks r).cell i).event u) ≤ Real.exp (-β*N)) :
    μ.real (nearOrigin r p i) ≤ (2*(48*(N^2)^2+3)+1)^4*Real.exp (-β*N) := by
  classical
  let c := r.tiles i
  let t := Real.sqrt (r.t (i+1))
  have ht : 0 < t := Real.sqrt_pos.mpr (r.pos _)
  let A := 48*(N^2)^2+3
  let I := Finset.univ.filter (fun u => (0:UnitTorus) ∈ Metric.ball (c.center u) (A*t))
  have hc : (I.card:ℝ) ≤ (2*A+1)^4 := by
    have hu := c.overlap ht (Real.sqrt_le_one.mpr (r.unit _ hi)) (by unfold A; positivity :
      0 < A) 0
    simp only [Set.indicator,Finset.sum_boole] at hu
    exact hu
  have hh : nearOrigin r p i ⊆ ⋃ u : I, ((p.masks r).cell i).event (u:Fin c.n) := by
    rintro ω ⟨u,hu,ho⟩
    refine Set.mem_iUnion.mpr ⟨⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩,ho⟩
    apply Metric.mem_ball.mpr
    exact hu.trans_lt (mul_lt_mul_of_pos_right (by unfold A; linarith) ht)
  refine (measureReal_mono hh).trans ((measureReal_iUnion_fintype_le _).trans
    ((Finset.sum_le_sum (fun (u:I) _ => ha u.val)).trans ?_))
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le

theorem wideSpill_rare (p : Paint Z) (hc : ShortCost s N)
    (ha : ∀ i < r.k, ∀ u, μ.real (((p.masks r).cell i).event u) ≤ Real.exp (-β*N)) :
    μ.real (wideSpill μ r p) ≤ Real.exp (-(β/2)*N) := by
  rw [wideSpill,Measure.real,measure_toMeasurable]
  refine (measureReal_iUnion_fintype_le (μ := μ) (fun i : Fin r.k => nearOrigin r p i)).trans
    ((Finset.sum_le_sum (fun (i : Fin r.k) _ => nearOrigin_bound p i.isLt (ha i i.isLt))).trans ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact hc r

omit [IsFiniteMeasure μ] in
theorem wide_silent (p : Paint Z) (d : Sample Z) (hn : 0 < n) {ω : Z}
    (ho : ω ∉ wideSpill μ r p) {i : ℕ} (hi : i < r.k)
    (v : UnitTorusL2) (hv : ∀ᵐ x ∂(volume : Measure UnitTorus),
      x ∉ outerBall N (Real.sqrt (r.t (i+1))) → v x = 0) :
    ((p.flow r hn).layer d i).K (fun _ => true) ω v = 0 := by
  have h₀ (y : UnitTorus) (hy : y ∈ outerBall N (Real.sqrt (r.t (i+1)))) : p.m i ω y = 0 := by
    by_contra he
    apply ho
    apply subset_toMeasurable
    refine Set.mem_iUnion.mpr ⟨⟨i,hi⟩,(r.tiles i).label y,?_,
      (p.active_iff r i _ ω).mpr ⟨y,rfl,he⟩⟩
    have hu : dist y 0 ≤ 48*(N^4*Real.sqrt (r.t (i+1))) := hy
    have hh : dist y ((r.tiles i).center ((r.tiles i).label y)) ≤
        Real.sqrt (r.t (i+1)) := (r.tiles i).near y
    change dist (0:UnitTorus) ((r.tiles i).center ((r.tiles i).label y)) ≤
      (48*(N^2)^2+2) * Real.sqrt (r.t (i+1))
    linarith only [hu,hh,dist_comm (0:UnitTorus) y,Real.sqrt_nonneg (r.t (i+1)),
      dist_triangle (0:UnitTorus) y ((r.tiles i).center ((r.tiles i).label y))]
  have hf : ((p.flow r hn).layer d i).K (fun _ => true) ω = Screen.multiplication (p.m i ω) :=
    p.full r hn d i ω
  rw [hf]
  apply Lp.ext
  have he : ⇑(0 : UnitTorusL2) =ᵐ[(volume : Measure UnitTorus)] 0 :=
    Lp.coeFn_zero ℂ 2 volume
  have hc : ∀ᵐ y ∂(volume : Measure UnitTorus),
      Screen.multiplication (p.m i ω) v y = (p.m i ω y:ℂ) * v y :=
    torusMultiplication_coe ⟨_,Complex.continuous_ofReal.comp (p.m i ω).continuous⟩ _
  filter_upwards [hv,hc,he] with y hy hh hz
  rw [hh,hz]
  change (p.m i ω y:ℂ) * v y = 0
  by_cases h : y ∈ outerBall N (Real.sqrt (r.t (i+1)))
  · rw [h₀ y h,Complex.ofReal_zero,zero_mul]
  · rw [hy h,mul_zero]

end Critical.Shield.Alarm
