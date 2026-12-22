import Critical.ClockProfileStopped

/-! Estimate the initial normalized mean from the backward scalar contraction, with both boundary layers retained. -/
noncomputable section
namespace Critical.TwoLoop.Physical
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped FixedMass InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 550000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    {β : ℝ} {s : Setup β} {m : Method s} {valid : Course Z m → Prop}
    {v : Visit μ valid} (r : v.Retained) (j : ℕ)




variable {r j} {G : KineticMatrix} {i C D N K δ l u ω a d : ℝ}



variable {b z η α₀ e τ t : ℝ}


theorem alpha_one_bound (hi : 0 < i) (hi' : i ≤ 1) (hd : 1 ≤ D) (hz : |z| ≤ D) :
    |integratedAlpha i z| ≤ 8*D := by
  have ha := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 3/2)
  have hb := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3/2)
  have hh : |(-6+3*Real.log (3/2))| ≤ 6 := by
    rw [abs_le]
    constructor <;> linarith only [ha,hb]
  rw [integratedAlpha_eq,alphaOne_eq]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul (3/2*i) z,abs_of_nonneg (sq_nonneg i),abs_of_pos (by positivity : 0 < 3/2*i)]
  have he := mul_le_mul hh (pow_le_one₀ hi.le hi') (sq_nonneg i) (by norm_num)
  have he' := mul_le_mul (mul_le_mul_of_nonneg_left hi' (by norm_num : (0:ℝ) ≤ 3/2))
    hz (abs_nonneg _) (by norm_num)
  linarith only [he,he',hd]

theorem price_at (hu : ω ≤ 1) (hn : 1 ≤ N) (hc : 1 ≤ C) (hN : C ≤ N)
    (hb : 0 < b) (hb' : b ≤ C/N) (hd : δ ≤ 1)
    (hl : δ*Real.log N ≤ ω*(t-l)) (hr : δ*Real.log N ≤ ω*(u-t)) :
    Profile.price b ω l u t ≤ 3*C*N^(-δ) := by
  have hp := zero_lt_one.trans_le hn
  have hc' := zero_lt_one.trans_le hc
  have h₀ : b ≤ 1 := hb'.trans ((div_le_one hp).mpr hN)
  have h₁ : b^(5/4:ℝ) ≤ C*N^(-δ) := by
    refine ((Real.rpow_le_rpow_of_exponent_ge hb h₀ (by norm_num : (1:ℝ) ≤ 5/4)).trans_eq
      (Real.rpow_one _)).trans (hb'.trans ?_)
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left
      (by simpa only [Real.rpow_neg_one] using
        Real.rpow_le_rpow_of_exponent_le hn (neg_le_neg hd)) hc'.le
  have h₂ (x : ℝ) (h : δ*Real.log N ≤ ω*x) : ω*Real.exp (-ω*x) ≤ C*N^(-δ) := by
    refine mul_le_mul (hu.trans hc) ?_ (Real.exp_pos _).le hc'.le
    rw [Real.rpow_def_of_pos hp,Real.exp_le_exp]
    linarith only [h]
  rw [Profile.price]
  linarith only [h₁,h₂ _ hl,h₂ _ hr]

theorem alpha_error (hi : 0 < i) (hi' : i ≤ 1) (hc : 1 ≤ C) (hD : C ≤ D)
    (hz : |z| ≤ D) (hb : 0 < b) (hb' : b ≤ C*τ)
    (he : e ≤ 3*C*τ) (h : |α₀ - (-i + b*integratedAlpha i z)| ≤ C*e) :
    |α₀+i| ≤ 11*C*D*τ := by
  have ha := alpha_one_bound hi hi' (hc.trans hD) hz
  have hw := mul_le_mul hb' ha (abs_nonneg _) (hb.trans_le hb').le
  rw [← abs_of_pos hb,← abs_mul] at hw
  have h₁ := mul_le_mul_of_nonneg_left he (zero_le_one.trans hc)
  have h₂ := mul_le_mul_of_nonneg_left hD (show 0 ≤ C*τ from (hb.trans_le hb').le)
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hw,abs_le.mp h,h₁,h₂]

theorem alpha_price (hc : 1 ≤ C) (hd : 1 ≤ D)
    (hi : 0 < i) (hi' : i ≤ 1)
    (hη : 0 ≤ η) (h₁ : η ≤ 1/2) (hτ : η ≤ τ)
    (h : |α₀+i| ≤ 11*C*D*τ) :
    |Real.exp η*α₀+i| ≤ 36*C*D*τ := by
  have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-η)) (Real.exp_pos η).le
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at he
  have hh : Real.exp η ≤ 3 := by
    linarith only [he,mul_le_mul_of_nonneg_left h₁ (Real.exp_pos η).le]
  have h₀ : |Real.exp η-1| ≤ 3*C*D*τ := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr hη))]
    have hcd : 1 ≤ C*D := one_le_mul_of_one_le_of_one_le hc hd
    linarith only [he,mul_le_mul_of_nonneg_right hh hη,hτ,
      mul_le_mul_of_nonneg_right hcd (hη.trans hτ)]
  have hz : |Real.exp η*(α₀+i)| ≤ 3*(11*C*D*τ) := by
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul hh h (abs_nonneg _) (by norm_num)
  have hz' : |i*(Real.exp η-1)| ≤ 1*(3*C*D*τ) := by
    rw [abs_mul,abs_of_pos hi]
    exact mul_le_mul hi' h₀ (abs_nonneg _) zero_le_one
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hz,abs_le.mp hz']

end Critical.TwoLoop.Physical
