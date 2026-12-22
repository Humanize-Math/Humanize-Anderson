import Critical.TangentBoundary
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Scale selection for (T:blocks). The cutoff threshold depends only
on the fixed constant, not on the number, order or lengths of the blocks. -/
noncomputable section
namespace Critical.Tangent
open Filter Topology
set_option maxHeartbeats 850000

structure Ready (C n B : ℝ) : Prop where
  large : 1 ≤ n
  ratio : 1 ≤ B
  constant : 0 ≤ C
  small : B^(-3/8:ℝ) ≤ 1/4
  absorb : 184*(1+C)*n^(-49/200:ℝ) ≤ 1
  terms : (110+52*C)*n^(-49/200:ℝ) + n^(-3/25:ℝ) ≤ 1/4

theorem Ready.eventually {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ n : ℝ in atTop, ∀ᶠ B : ℝ in atTop, Ready C n B := by
  have he : Tendsto (fun n : ℝ => n^(-49/200:ℝ)) atTop (𝓝 0) := by
    simpa only [neg_div] using tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 49/200)
  have hz : Tendsto (fun n : ℝ => n^(-3/25:ℝ)) atTop (𝓝 0) := by
    simpa only [neg_div] using tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 3/25)
  have hh : Tendsto (fun n : ℝ => n^(-3/8:ℝ)) atTop (𝓝 0) := by
    simpa only [neg_div] using tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 3/8)
  have ha := he.const_mul (184*(1+C))
  have hi := (he.const_mul (110+52*C)).add hz
  rw [mul_zero] at ha
  rw [mul_zero,add_zero] at hi
  filter_upwards [eventually_ge_atTop (1:ℝ),ha.eventually (gt_mem_nhds zero_lt_one),
    hi.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))] with n hn hn' hj
  filter_upwards [eventually_ge_atTop (1:ℝ),hh.eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))] with B hB hB'
  exact ⟨hn,hB,hc,le_of_lt hB',le_of_lt hn',le_of_lt hj⟩

namespace Ready

variable {C n B : ℝ} (h : Ready C n B) {A g R a z d : ℝ}

include h in
theorem enlarged (ha : 1 ≤ A) (hs : A^10 ≤ n^(1/200:ℝ))
    (hg : g ≤ n^(-1/4:ℝ)) {m : ℕ} (hm : m ≤ 10) :
    A^m*g ≤ n^(-49/200:ℝ) := by
  have hn := zero_lt_one.trans_le h.large
  have he := (pow_le_pow_right₀ ha hm).trans hs
  refine (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ A^m)).trans
    ((mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ n^(-1/4:ℝ))).trans_eq ?_)
  rw [← Real.rpow_add hn]
  norm_num

include h in
theorem contract (ha : 1 ≤ A) (hs : A^10 ≤ n^(1/200:ℝ))
    (hg : 0 < g) (hu : g ≤ n^(-1/4:ℝ)) (_hR : 0 ≤ R) (hR' : R ≤ A)
    (hr : R ≤ B^(1/8:ℝ)) (hz : 0 ≤ z) (hz' : z ≤ B^(1/2:ℝ))
    (hza : z ≤ A) (hforce : a*z ≤ A) (hd : d ≤ 1) :
    (R*(B⁻¹ + 110*A^2*g^2) + C*(4*A*g+d*(48*A*g)) + a*n^(-1/8:ℝ))*z ≤ 1/2 := by
  have hn := zero_lt_one.trans_le h.large
  have hb := zero_lt_one.trans_le h.ratio
  have hc := h.constant
  have hA := zero_lt_one.trans_le ha
  have hl : R*B⁻¹*z ≤ 1/4 := by
    refine le_trans ?_ h.small
    refine (mul_le_mul (mul_le_mul_of_nonneg_right hr (inv_nonneg.mpr hb.le)) hz'
      hz (by positivity)).trans_eq ?_
    rw [← Real.rpow_neg_one,← Real.rpow_add hb,← Real.rpow_add hb]
    norm_num
  have hg' := hu.trans (Real.rpow_le_one_of_one_le_of_nonpos h.large (by norm_num))
  have hk : R*A^2*g^2*z ≤ n^(-49/200:ℝ) := by
    refine le_trans ?_ (h.enlarged ha hs hu (by decide : 4 ≤ 10))
    calc
      _ ≤ A*A^2*g*A := by
        have hg₂ : g^2 ≤ g := by rw [sq]; exact mul_le_of_le_one_left hg.le hg'
        exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hR' (sq_nonneg _)) hg₂
          (sq_nonneg _) (by positivity)) hza hz (by positivity)
      _ = _ := by ring
  have hm : (4*A*g+d*(48*A*g))*z ≤ 52*n^(-49/200:ℝ) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (h.enlarged ha hs hu (by decide : 2 ≤ 10)) (by norm_num : (0:ℝ) ≤ 52))
    have ht := mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ 48*A*g)
    have hw := mul_le_mul_of_nonneg_right ht hz
    linarith only [hw,mul_le_mul_of_nonneg_left hza (by positivity : 0 ≤ A*g)]
  have he : a*n^(-1/8:ℝ)*z ≤ n^(-3/25:ℝ) := by
    rw [mul_right_comm]
    have h₁ := (le_self_pow₀ ha (by decide : 10 ≠ 0)).trans hs
    refine (mul_le_mul_of_nonneg_right (hforce.trans h₁)
      (by positivity : 0 ≤ n^(-1/8:ℝ))).trans_eq ?_
    rw [← Real.rpow_add hn]
    norm_num
  linarith only [hl,hk,mul_le_mul_of_nonneg_left hm hc,he,h.terms]

end Ready
end Critical.Tangent
