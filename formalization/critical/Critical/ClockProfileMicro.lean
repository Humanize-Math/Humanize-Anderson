import Critical.ClockProfileRun

/-! The two microscopic scalar calculations give the relative variance
estimate. No perturbation estimate for the reciprocal variance is used. -/
noncomputable section
namespace Critical.TwoLoop.Profile
set_option maxHeartbeats 440000

variable {b q D A t ℓ C K a M m Z : ℝ}

structure Microscopic (b q D A t ℓ C a : ℝ) where
  m : ℝ
  M : ℝ
  Z : ℝ
  matched : |m-t*M| ≤ q*C*a
  wick : |b-(q+q^2*Z+4*q*(1-Real.exp (-t))*M)| ≤ q^2*C*a
  backwards : |m+D/8*b| ≤ q*C*a
  lattice : |Z-(D*ℓ + A)| ≤ C*a

theorem Microscopic.close (h : Microscopic b q D A t ℓ C a)
    (ht : 0 < t) (hb : 0 < b) (hq : 0 < q) (hD : 0 < D)
    (hu : 0 ≤ a) (hc : 0 < C) (h₁ : b ≤ C*a) (h₂ : q ≤ C) (h₃ : D ≤ C)
    (hz : q*|h.Z| ≤ C^2*a) :
    D*|b-q| ≤ q*(14*C^3*a) := by
  have he : q*C*a ≤ C^2*a := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ hc.le) hu
  have hm : |t*h.M| ≤ 3*C^2*a := by
    have hu' := mul_le_mul h₃ h₁ hb.le hc.le
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp h.matched,abs_le.mp h.backwards,hu',he,
      mul_pos hD hb,mul_nonneg (sq_nonneg C) hu]
  obtain ⟨hl,hr,_⟩ := Endpoint.CubicTest.zero_mode ht
  have hM : |(1-Real.exp (-t))*h.M| ≤ 3*C^2*a := by
    rw [abs_mul,abs_of_pos hl]
    rw [abs_mul,abs_of_pos ht] at hm
    exact (mul_le_mul_of_nonneg_right hr (abs_nonneg _)).trans hm
  have hZ : |q*h.Z| ≤ C^2*a := by rwa [abs_mul,abs_of_pos hq]
  have hs : |b-q| ≤ q*(14*C^2*a) := by
    have h₀ : b-q = (b-(q+q^2*h.Z+4*q*(1-Real.exp (-t))*h.M)) +
        q*(q*h.Z) + 4*q*((1-Real.exp (-t))*h.M) := by ring
    rw [h₀]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    rw [abs_mul q,abs_of_pos hq,abs_mul (4*q),abs_of_pos (by positivity : 0 < 4*q)]
    linarith only [h.wick,mul_le_mul_of_nonneg_left hZ hq.le,
      mul_le_mul_of_nonneg_left hM hq.le,mul_le_mul_of_nonneg_left he hq.le]
  exact (mul_le_mul h₃ hs (abs_nonneg _) hc.le).trans_eq (by ring)

/-- Numerical conditions sufficient for the two-loop error allocation. -/
structure Size (C K N δ : ℝ) : Prop where
  unit : 1 ≤ C
  scale : 32*C^2 ≤ N
  limit : 512*C^4 ≤ K
  positive : 0 < δ
  upper : δ ≤ 1

namespace Size
variable {N δ : ℝ} (h : Size C K N δ)
include h

theorem large : 1 ≤ N := by nlinarith only [h.unit,h.scale]

theorem lower : 1/N ≤ N^(-δ) := by
  rw [one_div, ← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le h.large (by linarith only [h.upper])

theorem level (n : ℕ) (hn : n ≤ 4) : 512*C^n ≤ K := by
  refine le_trans ?_ h.limit
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.unit hn) (by norm_num)

theorem budget : 24*C ≤ K := by
  have hh := h.level 1 (by decide)
  rw [pow_one] at hh
  linarith only [hh,h.unit]

theorem bound : C ≤ K := by linarith only [h.budget,h.unit]

theorem control {i : ℝ} (hi : 0 < i) (hu : 16*i ≤ C) (hv : 1 ≤ i*C) :
    Control i C N K := by
  have hc : 0 < C := zero_lt_one.trans_le h.unit
  have h₂ : C ≤ i*C^2 := by linarith only [mul_le_mul_of_nonneg_right hv hc.le]
  have h₃ : C^2 ≤ i*C^3 := by linarith only [mul_le_mul_of_nonneg_right hv (sq_nonneg C)]
  have h₄ : C^3 ≤ i*C^4 := by linarith only [mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ C^3)]
  have ha (j : ℕ) (hj : j ≤ 4) := mul_le_mul_of_nonneg_left (h.level j hj) hi.le
  exact ⟨hi,h.unit,hu,by linarith only [h.scale,sq_nonneg C],h.bound,
    by linarith only [ha 2 (by decide),h₂,hc],
    by linarith only [ha 2 (by decide),ha 3 (by decide),ha 4 (by decide),
      h₂,h₃,h₄,hc,sq_nonneg C,pow_pos hc 3]⟩

end Size
end Critical.TwoLoop.Profile
