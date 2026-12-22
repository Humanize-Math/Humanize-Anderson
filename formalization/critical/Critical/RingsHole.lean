import Critical.RingsRayleigh

/-! The two-sided hole filling iteration for the local Rayleigh test.
The error tolerance of the infimizing vector is divided by the number
of cells before summing. The resulting bound is uniform in that number. -/
noncomputable section
namespace Critical.Shield.Rings
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Collar
open scoped FixedMass ComplexConjugate InnerProductSpace Topology
local instance ringsHoleInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 270000
local notation "ν₀" => (volume : Measure UnitTorus)
variable {r s t w k D C B n M : ℝ} {a : RealAxis.HeatSymbol} {z : UnitTorus}
    {G : KineticMatrix} {A : Hamiltonian} {V : UnitTorusOperator}

variable {R K α d L δ ε : ℝ} {S : Set UnitTorus} {j : ℕ}

theorem Layered.low_step (h : Layered A M n j) (p : Patch R K) (u : UnitTorusDomain)
    (v : Alarm.Stage a A t δ) (hu : Low a A t δ ε S u)
    (hδ : 0 < δ) (he : (p.I.card:ℝ)*ε ≤ 1)
    (hb : ∀ z : UnitTorus, ∀ {s : ℝ}, 0 < s → 9*s ≤ 1 → Nonempty (Pair z s B))
    (hs : 0 < s) (hR : R ≤ 1) (hr : 32768*s ≤ R)
    (hM : 0 ≤ M) (hn : 1 ≤ n) (hK : 0 ≤ K) (hL : 0 ≤ L) (ha : α ≤ 1/2)
    (ih : ∀ r : ℝ, 2*s ≤ r → r ≤ R → p.total u r ≤ L*(r/R)^α)
    (hw : R ≤ Real.sqrt t) (hs' : D*s ≤ R) (hg : Tight A (Real.sqrt t) d D) :
    d*p.total u s ≤
      48*B^2*(p.total u (128*s)-p.total u s) +
        (2*(j:ℝ)*loss B M n)*(L*(s/R)^α) +
        ((6*δ*K+1+4*K+2*j*far M*K)*‖(u:UnitTorusL2)‖^2)*(s/R)^2 := by
  let c : ∀ i, Pair (p.center i) s B := fun i =>
    (hb (p.center i) hs (by linarith only [hr,hR,hs])).some
  have h₀ : ∀ z : UnitTorus, ∀ {s : ℝ}, 0 < s → 9*s ≤ 1 → Nonempty (Gate z s B) :=
    fun z _ hx hy => ⟨(hb z hx hy).some.first⟩
  have hx := hu.total v p c hK hδ he (by linarith only [hr,hs])
  have hi (b : ∀ i, Gate (p.center i) s B) :
      s^2*(∑ i ∈ p.I, defect A (b i).p.cut u) ≤
        24*B^2*(p.total u (128*s)-p.total u s) +
        j*(loss B M n*(L*(s/R)^α) + far M*K*‖(u:UnitTorusL2)‖^2*(s/R)^2) := by
    have h₁ := Finset.sum_le_sum (s := Finset.range j) (fun l _ =>
      h.single p u b h₀ hs hR hr hM hn hK hL ha ih l)
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at h₁
    rw [Finset.mul_sum]
    exact (h.account_total p b u hs).trans (add_le_add le_rfl h₁)
  have he' := Finset.sum_le_sum (s := p.I) (fun i _ =>
    hg hs (hs'.trans hw) (c i).first u)
  rw [← Finset.mul_sum,← Finset.mul_sum] at he'
  have hh := he'.trans (mul_le_mul_of_nonneg_left hx (sq_nonneg _))
  rw [mul_add,mul_add] at hh
  have hp : 0 < R := by linarith only [hr,hs]
  have ht := v.pos
  have hu' : s^2*((6*δ*K+1+4*K)/t*‖(u:UnitTorusL2)‖^2) ≤
      ((6*δ*K+1+4*K)*‖(u:UnitTorusL2)‖^2)*(s/R)^2 := by
    rw [show s^2*((6*δ*K+1+4*K)/t*‖(u:UnitTorusL2)‖^2) =
      ((6*δ*K+1+4*K)*‖(u:UnitTorusL2)‖^2)*(s^2/t) by ring,div_pow]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hp)
      ((pow_le_pow_left₀ hp.le hw 2).trans_eq (Real.sq_sqrt ht.le))) (by positivity)
  change d*p.total u s ≤ _ at hh
  exact (hh.trans (add_le_add (add_le_add hu' (hi (fun i => (c i).first)))
    (hi (fun i => (c i).other)))).trans_eq (by ring)

private theorem squeeze_low {m m' c f g : ℝ}
    (hs : 0 < s) (hr : s ≤ R) (hd : 0 < d) (hc : 0 ≤ c) (hL : 0 ≤ L)
    (ha : α ≤ 1/2) (ha' : c*((128:ℝ)^α-1) ≤ d/4)
    (hf : f ≤ d/4) (hg : g ≤ d/4*L)
    (h : d*m ≤ c*(m'-m) + f*(L*(s/R)^α) + g*(s/R)^2)
    (ih : m' ≤ L*(128*s/R)^α) :
    m ≤ L*(s/R)^α := by
  have hR := hs.trans_le hr
  have hh : (s/R)^2 ≤ (s/R)^α := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge (by positivity) ((div_le_one hR).mpr hr)
      (by norm_num; linarith only [ha])
  rw [mul_div_assoc,Real.mul_rpow (by norm_num) (by positivity)] at ih
  have hi := mul_le_mul_of_nonneg_left ih hc
  have h₀ : 0 ≤ L*(s/R)^α := by positivity
  have h₁ := mul_le_mul_of_nonneg_right hf h₀
  have h₂ := mul_le_mul hg hh (sq_nonneg _) (by positivity)
  have h₃ := mul_le_mul_of_nonneg_right ha' h₀
  have h₄ := mul_nonneg hd.le h₀
  apply le_of_mul_le_mul_left _ (add_pos_of_pos_of_nonneg hd hc)
  linarith only [h,hi,h₁,h₂,h₃,h₄]

theorem Layered.decay_low (h : Layered A M n j) (p : Patch R K) (u : UnitTorusDomain)
    (hb : ∀ z : UnitTorus, ∀ {s : ℝ}, 0 < s → 9*s ≤ 1 → Nonempty (Pair z s B))
    (v : Alarm.Stage a A t δ) (hu : Low a A t δ ε S u)
    (hδ : 0 < δ) (he : (p.I.card:ℝ)*ε ≤ 1)
    (hR : R ≤ 1) (hw : R ≤ Real.sqrt t)
    (hM : 0 ≤ M) (hn : 1 ≤ n) (hK : 0 ≤ K) (hd : 0 < d) (hD : 32768 ≤ D)
    (hg : Tight A (Real.sqrt t) d D)
    (ha : α ≤ 1/2) (ha' : 48*B^2*((128:ℝ)^α-1) ≤ d/4)
    (hf : 2*(j:ℝ)*loss B M n ≤ d/4)
    (hsize : D*K*‖(u:UnitTorusL2)‖^2 ≤ L)
    (hrate : (6*δ*K+1+4*K+2*j*far M*K)*‖(u:UnitTorusL2)‖^2 ≤ d/4*L)
    (hs : 0 < s) (hr : s ≤ R) :
    p.total u s ≤ L*(s/R)^α := by
  have hp := hs.trans_le hr
  have hD' : 1 ≤ D := by linarith only [hD]
  have hD₀ := zero_lt_one.trans_le hD'
  have hL : 0 ≤ L := le_trans (by positivity) hsize
  obtain ⟨l,hl⟩ := pow_unbounded_of_one_lt (R/s) (by norm_num : (1:ℝ) < 2)
  have hx : R ≤ 2^l*s := ((div_lt_iff₀ hs).mp hl).le
  clear hl
  induction l generalizing s with
  | zero =>
    rw [pow_zero,one_mul] at hx
    refine (p.total_le hr u).trans ?_
    rw [le_antisymm hr hx,div_self hp.ne',Real.one_rpow,mul_one]
    exact (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hK hD') (sq_nonneg _)).trans hsize
  | succ l ih =>
    rcases le_or_gt (D*s) R with h₁|h₁
    · have h₂ : 32768*s ≤ R := (mul_le_mul_of_nonneg_right hD hs.le).trans h₁
      have h₃ (r : ℝ) (hr' : 2*s ≤ r) (hr₁ : r ≤ R) : p.total u r ≤ L*(r/R)^α := by
        have hr₀ : 0 < r := by linarith only [hr',hs]
        apply ih hr₀ hr₁
        rw [pow_succ,mul_assoc] at hx
        exact hx.trans (mul_le_mul_of_nonneg_left hr' (by positivity))
      exact squeeze_low hs hr hd (by positivity) hL ha ha' hf hrate
        (h.low_step p u v hu hδ he hb hs hR h₂ hM hn hK hL ha h₃ hw h₁ hg)
        (h₃ _ (by linarith only [hs]) (by linarith only [h₂,hs]))
    refine (p.total_le hr u).trans ?_
    have h₂ : 1 ≤ D*(s/R)^α := by
      have h₃ : 1 ≤ D*(s/R) := by
        rw [← mul_div_assoc]
        exact (one_le_div hp).mpr h₁.le
      refine h₃.trans (mul_le_mul_of_nonneg_left ?_ hD₀.le)
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
        (show 0 < s/R by positivity) ((div_le_one hp).mpr hr) (show α ≤ 1 by linarith only [ha])
    exact (le_mul_of_one_le_right (by positivity : 0 ≤ K*‖(u:UnitTorusL2)‖^2) h₂).trans
      ((le_of_eq (by ring : K*‖(u:UnitTorusL2)‖^2*(D*(s/R)^α) =
        D*K*‖(u:UnitTorusL2)‖^2*(s/R)^α)).trans
        (mul_le_mul_of_nonneg_right hsize (by positivity)))

end Critical.Shield.Rings
