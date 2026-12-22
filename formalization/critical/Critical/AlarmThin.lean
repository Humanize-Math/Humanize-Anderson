import Critical.AlarmFaults
import Critical.AlarmAgreement
import Critical.SeedPacking

/-! Locality at the observation radius despite a longer exact dependency
range. Stop the replay at radius w/n. Any later activation touching the
ball of interest is among polynomially many cells of the controlled
prefix. For very large test balls no shortening is necessary. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Modes Seed Method Filter Readout
open scoped ENNReal FixedMass InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β N τ n w R : ℝ} {s : Setup β} (m : Method s) (r : Mesh s N τ)
  {j l : ℕ}

theorem shorten (hn : 0 < n) (hw : 0 < w) (hj : j < r.k) :
    ∃ l ≤ j, m.cost r n l ≤ m.dependency*w ∧
      ∀ k ∈ Finset.Ico l j, w ≤ n*Real.sqrt (r.t (k+1)) := by
  induction j with
  | zero =>
    refine ⟨0,le_rfl,?_,by simp⟩
    rw [cost, Finset.range_zero, Finset.sum_empty]
    exact mul_nonneg m.dependency_pos.le hw.le
  | succ j ih =>
    by_cases h : n*Real.sqrt (r.t (j+1)) ≤ w
    · refine ⟨j+1,le_rfl,?_,by simp⟩
      exact (m.cost_bound r hn _ (Nat.lt_of_succ_lt hj)).trans
        ((mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left h m.dependency_pos.le))
    obtain ⟨l,hl,hh,he⟩ := ih (Nat.lt_of_succ_lt hj)
    refine ⟨l,Nat.le_succ_of_le hl,hh,?_⟩
    intro k hk
    obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp hk
    rcases (Nat.le_of_lt_succ h₂).eq_or_lt with heq|hk'
    · subst k
      exact le_of_not_ge h
    · exact he k (Finset.mem_Ico.mpr ⟨h₁,hk'⟩)

theorem shorten_scaled (hn : 0 < n) (hw : 0 < w) (hj : j < r.k)
    (ht : r.t j ≤ w^2) (hR : 1 ≤ R) :
    ∃ l ≤ j, m.cost r n l ≤ m.dependency*(R*w) ∧
      ∀ k ∈ Finset.Ico l j, R ≤ n ∧ w ≤ n*Real.sqrt (r.t (k+1)) := by
  rcases le_total R n with h|h
  · obtain ⟨l,hl,hc,he⟩ := shorten m r hn hw hj
    exact ⟨l,hl,hc.trans (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left hw.le hR) m.dependency_pos.le),fun k hk => ⟨h,he k hk⟩⟩
  refine ⟨j,le_rfl,?_,by simp⟩
  cases j with
  | zero =>
    rw [cost, Finset.range_zero, Finset.sum_empty]
    exact mul_nonneg m.dependency_pos.le (mul_nonneg (hn.le.trans h) hw.le)
  | succ j =>
    have hh := Real.sqrt_le_iff.mpr ⟨hw.le,ht⟩
    exact (m.cost_bound r hn _ (Nat.lt_of_succ_lt hj)).trans
      ((mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul h hh (Real.sqrt_nonneg _) (hn.le.trans h)) m.dependency_pos.le))

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsFiniteMeasure μ]
  {m r}

def spill (r : Mesh s N τ) (active : ∀ k, Fin (r.tiles k).n → Set Z)
    (l j : ℕ) (x : UnitTorus) (w R : ℝ) :=
  {ω | ∃ k ∈ Finset.Ico l j, ∃ i, dist x ((r.tiles k).center i) ≤
    48*(R*w)+2*Real.sqrt (r.t (k+1)) ∧ ω ∈ active k i}

private theorem crowded {L b : ℝ} (hb : 0 < b) (hu : b ≤ 1) (c : Seed.Cover b)
    (x : UnitTorus) (active : Fin c.n → Set Z)
    (ha : ∀ i, μ.real (active i) ≤ L)
    (hn : 0 < n) (hR : 1 ≤ R) (hR' : R ≤ n) (hw : w ≤ n*b) :
    μ.real {ω | ∃ i, dist x (c.center i) ≤ 48*(R*w)+2*b ∧ ω ∈ active i} ≤
      (2*(48*n^2+3)+1)^4*L := by
  classical
  let a := 48*n^2+3
  have hc : 48*(R*w)+2*b < a*b := by
    have hh := mul_le_mul_of_nonneg_left hw (zero_le_one.trans hR)
    have ht := mul_le_mul_of_nonneg_right hR' (mul_nonneg hn.le hb.le)
    unfold a
    linarith only [ht,hh,hb]
  let I := Finset.univ.filter (fun i => x ∈ Metric.ball (c.center i) (a*b))
  have hi : (I.card:ℝ) ≤ (2*a+1)^4 := by
    have he := c.overlap hb hu (by unfold a; positivity : 0 < a) x
    simp only [Set.indicator,Finset.sum_boole] at he
    exact he
  have hsub : {ω | ∃ i, dist x (c.center i) ≤ 48*(R*w)+2*b ∧ ω ∈ active i} ⊆
      ⋃ i : I, active i := by
    rintro z ⟨i,hi',he⟩
    exact Set.mem_iUnion.mpr ⟨⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Metric.mem_ball.mpr (hi'.trans_lt hc)⟩⟩,he⟩
  have hL : 0 ≤ L := by
    exact measureReal_nonneg.trans (ha (c.label x))
  refine (measureReal_mono hsub).trans ((measureReal_iUnion_fintype_le _).trans
    ((Finset.sum_le_sum (fun i _ => ha (i : I))).trans ?_))
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hi hL

theorem spill_bound {L : ℝ} (active : ∀ k, Fin (r.tiles k).n → Set Z)
    (x : UnitTorus) (hj : j < r.k) (hn : 0 < n) (hR : 1 ≤ R)
    (h : ∀ k ∈ Finset.Ico l j, R ≤ n ∧ w ≤ n*Real.sqrt (r.t (k+1)))
    (ha : ∀ k < j, ∀ i, μ.real (active k i) ≤ L) (hL : 0 ≤ L) :
    μ.real (spill r active l j x w R) ≤
      (r.k:ℝ) * ((2*(48*n^2+3)+1)^4*L) := by
  let I := Finset.Ico l j
  let E (k : I) := {ω | ∃ i, dist x ((r.tiles k).center i) ≤
    48*(R*w)+2*Real.sqrt (r.t (k+1)) ∧ ω ∈ active k i}
  have hh : spill r active l j x w R = ⋃ k : I, E k := by
    ext z
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨k,hk,hz⟩
      exact ⟨⟨k,hk⟩,hz⟩
    · rintro ⟨⟨k,hk⟩,hz⟩
      exact ⟨k,hk,hz⟩
  rw [hh]
  refine (measureReal_iUnion_fintype_le E).trans ((Finset.sum_le_sum
    (g := fun _ => (2*(48*n^2+3)+1)^4*L) ?_).trans ?_)
  · intro k _
    have hk : k.val < j := (Finset.mem_Ico.mp k.property).2
    exact crowded (Real.sqrt_pos.mpr (r.pos _))
      (Real.sqrt_le_one.mpr (r.unit _ (hk.trans hj))) (r.tiles k) x
      (active k) (ha _ hk) hn hR (h _ k.property).1 (h _ k.property).2
  · rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hc : I.card ≤ r.k := by
      rw [show I = Finset.Ico l j from rfl, Nat.card_Ico]
      omega
    exact_mod_cast hc

theorem spill_cost (s : Setup β) :
    ∀ᶠ L : ℝ in atTop, ∀ {N τ n : ℝ} (r : Mesh s N τ), N ≤ L → 0 < n → n ≤ L →
      (r.k:ℝ)*((2*(48*n^2+3)+1)^4*Real.exp (-(β/2)*L)) ≤ Real.exp (-(β/4)*L) := by
  let C := |s.loss.K| * 103^4
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(9:ℕ))
    (β/4) (div_pos s.beta (by norm_num))).const_mul C
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one),eventually_ge_atTop (1:ℝ)]
    with L hL hh
  intro N τ n r hN hn hn'
  have hL₀ := zero_lt_one.trans_le hh
  have hk : 0 ≤ s.loss.K := by
    have := Real.log_pos (by linarith only [s.ratio] : 1 < 1+s.g)
    exact le_trans (by positivity) s.capacity
  have hc : (r.k:ℝ) ≤ |s.loss.K| * L := r.count.trans
    ((mul_le_mul_of_nonneg_left hN hk).trans_eq (by rw [abs_of_nonneg hk]))
  have h : 2*(48*n^2+3)+1 ≤ 103*L^2 := by
    nlinarith only [pow_le_pow_left₀ hn.le hn' 2,one_le_pow₀ (n := 2) hh]
  rw [Real.rpow_natCast] at hL
  have h₁ := mul_le_mul_of_nonneg_right hL.le (Real.exp_pos (-(β/4)*L)).le
  rw [one_mul,mul_assoc C, mul_assoc (L^9), ← Real.exp_add,show -(β/4)*L+(-(β/4)*L) = -(β/2)*L by ring] at h₁
  refine le_trans (mul_le_mul hc (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) h 4) (Real.exp_pos _).le) (by positivity) (by positivity)) ?_
  refine le_trans (le_of_eq ?_) h₁
  unfold C
  ring

theorem spill_rare (active : ∀ k, Fin (r.tiles k).n → Set Z)
    (x : UnitTorus) (hj : j < r.k) (hn : 0 < n) (hR : 1 ≤ R)
    (h : ∀ k ∈ Finset.Ico l j, R ≤ n ∧ w ≤ n*Real.sqrt (r.t (k+1)))
    {L : ℝ} (hn' : n ≤ L) (ha : ∀ k < j, ∀ i, μ.real (active k i) ≤ Real.exp (-(β/2)*L))
    (hc : (r.k:ℝ)*((2*(48*n^2+3)+1)^4*Real.exp (-(β/2)*L)) ≤ Real.exp (-(β/4)*L)) :
    μ (spill r active l j x w R) ≤ ENNReal.ofReal ((Real.exp (-(β/8*R)))^2) := by
  by_cases hh : l < j
  · have hr := (h l (Finset.mem_Ico.mpr ⟨le_rfl,hh⟩)).1.trans hn'
    rw [← ofReal_measureReal (μ := μ) (s := spill r active l j x w R) (measure_ne_top μ _)]
    apply ENNReal.ofReal_le_ofReal
    refine ((spill_bound active x hj hn hR h ha (Real.exp_pos _).le).trans hc).trans ?_
    rw [sq,← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left hr s.beta.le])
  · have he : spill r active l j x w R = ∅ := by
      refine Set.eq_empty_of_subset_empty ?_
      rintro _ ⟨k,hk,_⟩
      exact (hh (lt_of_le_of_lt (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2)).elim
    rw [he,measure_empty]
    exact bot_le

theorem quiet (p : Paint Z) (d : Sample Z) (hn : 0 < n) (hl : l ≤ j)
    (x : UnitTorus) {z : Z}
    (hz : z ∉ spill r (fun k => ((p.masks r).cell k).event) l j x w R) :
    AgreeOn (((p.flow r hn).layer d j).start.A z)
      (((p.flow r hn).layer d l).start.A z) x (48*(R*w)) := by
  intro u hu
  let b := p.flow r hn
  suffices hh : ∀ k, l ≤ k → k ≤ j →
      (b.layer d k).start.A z u = (b.layer d l).start.A z u by
    exact congrArg (fun v => (⟪v,(u:UnitTorusL2)⟫_ℂ).re) (hh j hl le_rfl)
  intro k hk
  induction hk with
  | refl => exact fun _ => rfl
  | @step k hk ih =>
    intro hkj
    let a := Real.sqrt (r.t (k+1))
    have ha : 0 < a := Real.sqrt_pos.mpr (r.pos _)
    let L := b.layer d k
    let T := 48*(R*w)
    have ht : Screen.Truncated (L.full z) n :=
      ⟨rfl,_,L.measurable,L.range,χ_inner (r.pos _),χ_outer (r.pos _),rfl⟩
    have hs : MeasurableSet (testing T x) := measurableSet_closedBall
    have he : MeasurableSet (testing (T+a) x) := measurableSet_closedBall
    have hi : Inside (L.Φ u) x (T+a) := (ht.spread hs he (by
        intro y hy z' hz'
        have hh : T+a < dist y x := lt_of_not_ge hy
        have hg : dist z' x ≤ T := hz'
        change a/10 ≤ dist y z'
        linarith only [dist_triangle y z' x,hh,hg,ha])).vanish _ hu
    have h₁ : ∀ y ∈ testing (T+a) x, p.m k z y = 0 := by
      intro y hy
      by_contra he
      refine hz ⟨k,Finset.mem_Ico.mpr ⟨hk,hkj⟩,(r.tiles k).label y,?_,
        (p.active_iff r k _ z).mpr ⟨y,rfl,he⟩⟩
      have hh : dist y x ≤ T+a := hy
      have hv : dist y ((r.tiles k).center ((r.tiles k).label y)) ≤ a := (r.tiles k).near y
      change dist x _ ≤ T+2*a
      linarith only [hh,hv,dist_comm x y,dist_triangle x y ((r.tiles k).center ((r.tiles k).label y))]
    have h₂ : (L.full z).K (L.Φ u) = 0 := by
      rw [show (L.full z).K = Screen.multiplication (p.m k z) from p.full r hn d k z]
      apply Lp.ext
      have he : ⇑(0 : UnitTorusL2) =ᵐ[(volume : Measure UnitTorus)] 0 :=
        Lp.coeFn_zero ℂ 2 volume
      have hc : ∀ᵐ y ∂(volume : Measure UnitTorus),
          Screen.multiplication (p.m k z) (L.Φ u) y = (p.m k z y:ℂ) * (L.Φ u) y :=
        torusMultiplication_coe ⟨_,Complex.continuous_ofReal.comp (p.m k z).continuous⟩ _
      filter_upwards [hi,hc,he] with y hy hh hv
      rw [hh,hv]
      change (p.m k z y:ℂ) * (L.Φ u) y = 0
      by_cases h : y ∈ testing (T+a) x
      · rw [h₁ y h,Complex.ofReal_zero,zero_mul]
      · rw [hy h,mul_zero]
    change (L.sample (fun _ => true)).A z u = _
    rw [L.full_apply _ s.amp]
    have he : (L.full z).U u = 0 := by
      change (((L.full z).M/L.t:ℝ):ℂ) • L.Φ.adjoint ((L.full z).K (L.Φ u)) = 0
      rw [h₂,map_zero,smul_zero]
    rw [he,add_zero]
    exact ih (Nat.le_of_succ_le hkj)


end Critical.Shield.Alarm

