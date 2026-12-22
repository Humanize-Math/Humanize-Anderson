import Critical.ClockProfilePredict

/-! Uniform power envelopes for the product term. -/
noncomputable section
namespace Critical.TwoLoop.Physical
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 550000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    {β : ℝ} {s : Setup β} {m : Method s} {valid : Course Z m → Prop}
    {v : Visit μ valid} (r : v.Retained) (j : ℕ)




variable {r j} {G : KineticMatrix} {i C D N K δ l u ω a d : ℝ}




open Return.Difference


variable {t : ℝ}


variable {c b E : ℝ}

theorem control_power (h : Profile.Control i D N K)
    (hu : 1 ≤ C) (hr : C*Profile.allowance i C ≤ D) (hc : 1 ≤ c) (hn : N = c^16) :
    C ≤ c^2 := by
  have hp := zero_lt_one.trans_le hu
  have h₀ : C^4 ≤ D := by
    refine le_trans ?_ hr
    unfold Profile.allowance
    linarith only [sq_nonneg C,show 0 ≤ C^3 by positivity,
      show 0 ≤ C^3*i^2 by positivity,show 0 ≤ C^4 by positivity]
  by_contra! h'
  have he := pow_lt_pow_left₀ h' (sq_nonneg c) (by decide : (4:ℕ) ≠ 0)
  rw [← pow_mul] at he
  have hf := pow_lt_pow_left₀ (he.trans_le h₀) (by positivity) (by decide : (2:ℕ) ≠ 0)
  rw [← pow_mul] at hf
  change c^16 < D^2 at hf
  rw [← hn] at hf
  linarith only [h.large,hf,sq_nonneg D]

theorem power_ranges (hc : 1 ≤ c) (hn : N = c^16) (hC : C ≤ c^2)
    (hb : b ≤ C/N) (hi : 1/b ≤ C*N) :
    b ≤ 1/c^14 ∧ 1/b ≤ c^18 := by
  subst N
  have hp := zero_lt_one.trans_le hc
  constructor
  · exact hb.trans ((div_le_div_of_nonneg_right hC (by positivity : 0 ≤ c^16)).trans_eq
      (by field_simp; ring))
  · exact hi.trans ((mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ c^16)).trans_eq
      (by ring))

theorem price_sandwich (hc : 1 ≤ c) (hb : 0 < b) (hb' : b ≤ 1/c^14)
    (hi : 1/b ≤ c^18) (hw : 0 < ω) (hu : ω ≤ 1) (hl : l ≤ t) (hr : t ≤ u) :
    1/c^23 ≤ Profile.price b ω l u t ∧ Profile.price b ω l u t ≤ 3 := by
  have hp := zero_lt_one.trans_le hc
  have h₀ : 1/c^18 ≤ b := by
    rw [div_le_iff₀ (by positivity : 0 < c^18),mul_comm]
    exact (div_le_iff₀ hb).mp hi
  have hx : 1/c^23 ≤ b^(5/4:ℝ) := by
    refine le_trans ?_ (Real.rpow_le_rpow (by positivity) h₀ (by norm_num : (0:ℝ) ≤ 5/4))
    rw [Real.div_rpow (by norm_num) (by positivity),Real.one_rpow]
    apply one_div_le_one_div_of_le (by positivity)
    rw [← Real.rpow_natCast_mul hp.le,← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hc (by norm_num)
  have hy : b^(5/4:ℝ) ≤ 1 := Real.rpow_le_one hb.le
    (hb'.trans (one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ hc) |>.trans_eq (by norm_num)))
    (by norm_num)
  have hz (x : ℝ) (hx : 0 ≤ x) : ω*Real.exp (-ω*x) ≤ 1 := by
    refine (mul_le_of_le_one_right hw.le (Real.exp_le_one_iff.mpr ?_)).trans hu
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hw.le) hx
  unfold Profile.price
  constructor
  · exact hx.trans (le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity))
  · linarith only [hy,hz _ (sub_nonneg.mpr hl),hz _ (sub_nonneg.mpr hr)]

end Critical.TwoLoop.Physical
