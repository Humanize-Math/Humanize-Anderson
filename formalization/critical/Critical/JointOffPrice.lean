import Critical.JointOffDriftCost

/-! The price of a single interval is evaluated at its larger radius.
Both eigenmode insertions and continuous velocities can use this
normalization, including the two partial intervals at either end. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000



variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
    {C D J L q R a b x : ℝ} {Y : Z → ℝ} {k : ℕ}

def Colored.inflate (h : Colored μ L q C k Y) (hc : 0 ≤ C) (hcd : C ≤ D)
    (hl : 1 ≤ L) (hq : 0 < q) : Colored μ L q D k Y where
  colors := h.colors
  count := h.count.trans (mul_le_mul_of_nonneg_right hcd (by positivity))
  size := h.size
  cell := h.cell
  measurable := h.measurable
  indep := h.indep
  pow := h.pow
  mom i j p := by
    have hl' := Real.log_nonneg hl
    have hl₀ := zero_lt_one.trans_le hl
    exact (h.mom i j p).trans (pow_le_pow_left₀ (by unfold Source.scalar; positivity)
      (Source.scalar_mono hl hcd k p) p)
  w := h.w
  weight i j := (h.weight i j).trans hcd
  quadratic i := (h.quadratic i).trans hcd
  localized := h.localized.mono fun _ hh =>
    hh.trans (mul_le_mul_of_nonneg_right hcd (by positivity))

abbrev price (C L q : ℝ) :=
  nonlinearIncrementThreshold C ((1+Real.log L)^8) L 1 q

theorem price_nonneg (hc : 0 ≤ C) (hq : 0 < q) : 0 ≤ price C L q := by
  unfold price nonlinearIncrementThreshold
  positivity

theorem price_mono (h : C ≤ D) (hq : 0 < q) : price C L q ≤ price D L q := by
  unfold price nonlinearIncrementThreshold
  exact mul_le_mul_of_nonneg_right h (by positivity)

theorem price_sum (C D L q : ℝ) : price C L q + price D L q = price (C+D) L q :=
  (add_mul _ _ _).symm

theorem price_floor (hl : 1 ≤ L) (hq : 0 < q) : 1/L ≤ price 1 L q := by
  have hh := Real.log_nonneg hl
  have hL := zero_lt_one.trans_le hl
  have hsq : Real.sqrt L ≤ L := Real.sqrt_le_iff.mpr ⟨hL.le,by nlinarith⟩
  simp only [price,nonlinearIncrementThreshold,one_pow,one_mul,Real.log_one,abs_zero,add_zero]
  refine (one_div_le_one_div_of_le (Real.sqrt_pos.mpr hL) hsq).trans ?_
  refine le_add_of_le_of_nonneg (le_mul_of_one_le_left (by positivity)
    (one_le_pow₀ (by simp))) (by positivity) |>.trans' ?_
  refine le_add_of_le_of_nonneg (le_mul_of_one_le_right (by positivity)
    (one_le_pow₀ (by simp [hh]))) (by positivity)

theorem radius_log (hr : 0 < R) (hx : x ≤ b) (hd : b-x ≤ 1) :
    1+|Real.log (Real.exp x/R)| ≤ 2*(1+|Real.log (Real.exp b/R)|) := by
  rw [Real.log_div (Real.exp_pos _).ne' hr.ne',Real.log_exp,
    Real.log_div (Real.exp_pos _).ne' hr.ne',Real.log_exp]
  have h := abs_sub_le x b (Real.log R)
  rw [abs_of_nonpos (sub_nonpos.mpr hx)] at h
  linarith only [h,hd,abs_nonneg (b-Real.log R)]

theorem price_at_end (hc : 0 ≤ C) (hr : 0 < R) (hx : x ≤ b) (hd : b-x ≤ 1) :
    price C L (Real.exp x/R) ≤ price (16*C) L (Real.exp b/R) := by
  have hl := radius_log hr hx hd
  have hh := div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hx) hr.le
  simp only [price,nonlinearIncrementThreshold,one_pow,one_mul,Real.log_one,abs_zero,add_zero]
  refine le_trans (b := C*((2*(1+|Real.log (Real.exp b/R)|))^4*
    (1/Real.sqrt L*(1+Real.log L)^8+(Real.exp b/R)^2)+(Real.exp b/R)^3)) ?_ ?_
  · gcongr
  rw [mul_pow (2:ℝ)]
  nlinarith only [mul_nonneg hc (show 0 ≤ (Real.exp b/R)^3 by positivity)]

end Critical.Shield.Alarm.OffBall
