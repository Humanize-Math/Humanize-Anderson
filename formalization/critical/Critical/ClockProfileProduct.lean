import Critical.ClockProfileBowl

/-! The finite difference of the product of means at a positive heat time. -/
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


variable {m t q y : ℝ}

theorem one_less_exp (ht : 0 ≤ t) :
    0 ≤ 1-Real.exp (-t) ∧ 1-Real.exp (-t) ≤ t ∧
      |1-Real.exp (-t)-t| ≤ t^2 := by
  have he := Real.add_one_le_exp (-t)
  have hz := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  have hx := mul_le_mul_of_nonneg_right (Real.add_one_le_exp t) (Real.exp_pos (-t)).le
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at hx
  refine ⟨sub_nonneg.mpr hz,by linarith only [he],?_⟩
  rw [abs_le]
  constructor <;> linarith only [he,hx,mul_le_mul_of_nonneg_left he ht,sq_nonneg t]

theorem short_price (ht : 0 < t) (hu : t ≤ 1/2) (hq : 0 ≤ q) (hb : q ≤ 192) :
    |Real.exp t*(1-Real.exp (-(t*q)))/t - q| ≤ 40000*t := by
  obtain ⟨ha,hc,hd⟩ := one_less_exp (mul_nonneg ht.le hq)
  have hg := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-t)) (Real.exp_pos t).le
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at hg
  have hh : Real.exp t ≤ 2 := by
    linarith only [hg,mul_le_mul_of_nonneg_left hu (Real.exp_pos t).le]
  have hw : |Real.exp t-1| ≤ 2*t := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr ht.le))]
    linarith only [hg,mul_le_mul_of_nonneg_right hh ht.le]
  have h₁ := mul_le_mul_of_nonneg_left hb ht.le
  have he := mul_le_mul hw (hc.trans h₁) ha (by positivity)
  have he' : Real.exp t*(1-Real.exp (-(t*q)))-q*t =
      (Real.exp t-1)*(1-Real.exp (-(t*q)))+(1-Real.exp (-(t*q))-t*q) := by ring
  rw [show Real.exp t*(1-Real.exp (-(t*q)))/t - q =
      (Real.exp t*(1-Real.exp (-(t*q)))-q*t)/t by field_simp; ring,abs_div,abs_of_pos ht,div_le_iff₀ ht,he']
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg ha]
  linarith only [he,hd,pow_le_pow_left₀ (mul_nonneg ht.le hq) h₁ 2,sq_nonneg t]

theorem mean_product_error (ht : 0 < t) (hu : t ≤ 1/2) (hq : 0 ≤ q) (hb : q ≤ 192)
    (hm : |m| ≤ 1) (hd : |d| ≤ 1) (hy : m = t*Real.exp (-t)*y) :
    |2*t*Real.exp (-t)*y^2 - 2*t*Real.exp (-(t*(1+q)))*(y-d)^2 -
      (2*m^2*q + 4*m*d)| ≤ 81000*t := by
  have hs := short_price ht hu hq hb
  have h₁ : |2*m^2*(Real.exp t*(1-Real.exp (-(t*q)))/t - q)| ≤ 2*(40000*t) := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*m^2)]
    have hh := pow_le_one₀ (abs_nonneg _) hm (n := 2)
    rw [sq_abs] at hh
    exact mul_le_mul (by linarith only [hh]) hs (abs_nonneg _) (by norm_num)
  have h₂ : |4*m*d*(1-Real.exp (-(t*q)))| ≤ 4*(192*t) := by
    obtain ⟨hp,hl,_⟩ := one_less_exp (mul_nonneg ht.le hq)
    rw [abs_mul,abs_of_nonneg hp,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)]
    have h₀ : 4*|m| * |d| ≤ 4 := by
      exact (mul_le_of_le_one_right (by positivity) hd).trans
        (mul_le_of_le_one_right (by norm_num) hm)
    exact mul_le_mul h₀ (hl.trans (by linarith only [mul_le_mul_of_nonneg_left hb ht.le]))
      hp (by norm_num)
  have h₃ : |2*t*Real.exp (-(t*(1+q)))*d^2| ≤ 2*t := by
    rw [abs_of_nonneg (by positivity)]
    have hh := pow_le_one₀ (abs_nonneg _) hd (n := 2)
    rw [sq_abs] at hh
    exact (mul_le_of_le_one_right (by positivity) hh).trans (mul_le_of_le_one_right
      (by positivity) (Real.exp_le_one_iff.mpr (by simp only [neg_nonpos]; positivity)))
  have he : 2*t*Real.exp (-t)*y^2 - 2*t*Real.exp (-(t*(1+q)))*(y-d)^2 -
      (2*m^2*q + 4*m*d) = 2*m^2*(Real.exp t*(1-Real.exp (-(t*q)))/t-q) -
        4*m*d*(1-Real.exp (-(t*q))) - 2*t*Real.exp (-(t*(1+q)))*d^2 := by
    rw [hy,show -(t*(1+q)) = -t + -(t*q) by ring,Real.exp_add,Real.exp_neg t]
    field_simp
    ring
  rw [he,abs_le]
  constructor <;> linarith only [abs_le.mp h₁,abs_le.mp h₂,abs_le.mp h₃,ht]

end Critical.TwoLoop.Physical
