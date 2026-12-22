import Critical.RingsBudget

/-! Uniform power decay of the summed local mass. The inductive scale
is the number of doublings required to reach the packing radius. -/
noncomputable section
namespace Critical.Shield.Rings
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Collar
open scoped FixedMass ComplexConjugate InnerProductSpace Topology
local instance ringsSqueezeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 270000
local notation "ν₀" => (volume : Measure UnitTorus)
variable {r s t w k D C B n M : ℝ} {a : RealAxis.HeatSymbol} {z : UnitTorus}
    {G : KineticMatrix} {A : Hamiltonian} {V : UnitTorusOperator}

variable {R K α d L : ℝ} {j : ℕ}

private theorem squeeze {m m' c f g : ℝ}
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

theorem Layered.decay (h : Layered A M n j) (p : Patch R K) (u : UnitTorusDomain)
    (hb : ∀ z : UnitTorus, ∀ {s : ℝ}, 0 < s → 9*s ≤ 1 → Nonempty (Gate z s B))
    (hR : R ≤ 1) (hw : R ≤ w)
    (hM : 0 ≤ M) (hn : 1 ≤ n) (hK : 0 ≤ K) (hd : 0 < d) (hD : 32768 ≤ D)
    (hg : Tight A w d D)
    (ha : α ≤ 1/2) (ha' : 24*B^2*((128:ℝ)^α-1) ≤ d/4)
    (hf : (j:ℝ)*loss B M n ≤ d/4)
    (hsize : D*K*‖(u:UnitTorusL2)‖^2 ≤ L)
    (hrate : R^2*K*‖A u‖*‖(u:UnitTorusL2)‖ +
      j*far M*K*‖(u:UnitTorusL2)‖^2 ≤ d/4*L)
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
      exact squeeze hs hr hd (by positivity) hL ha ha' hf hrate
        (h.budget p u hb hs hR h₂ hM hn hK hL ha h₃ hw h₁ hg)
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
