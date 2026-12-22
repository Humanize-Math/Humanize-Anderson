import Critical.PivotShort
import Critical.PivotMatch

/-! The solution of the mass equation lies in the small
microscopic interval. Thus the cubic variance expansion is needed
only there, including when proving uniqueness of the matched pair. -/
noncomputable section
namespace Critical.Tangent.Radii
open Filter Topology
set_option maxHeartbeats 320000

variable {N A B θ C L t x y g : ℝ} {j k : ℕ}


theorem Regime.short_bound (h : Regime C N θ) (p : Fit N A θ)
    (hl : A ≤ L) (hu : L ≤ A+1) (hq : g^2*N ≤ 64) :
    2*C*amplitude N A θ L g ^ 2 ≤ N := by
  have hn := zero_lt_one.trans p.positive
  have hc := h.ready.constant
  have ht := p.amplitude_square hl hu hq
  have hh : 16*Real.exp 4 ≤ (N^θ)^4 := by
    have hu := pow_le_pow_left₀ (by positivity) h.upper 4
    rw [mul_pow,← Real.exp_nat_mul] at hu
    norm_num at hu
    exact hu
  have he : 2*C*(64*Real.exp 4) ≤ 2*(N^θ)*(N^θ)^4 := by
    have hl := mul_le_mul h.constant hh (by positivity)
      (Real.rpow_nonneg hn.le θ)
    linarith only [hl]
  refine (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2*C)).trans ?_
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right he
    (by positivity : 0 ≤ N^(-24/25:ℝ))).trans ?_
  rw [mul_assoc (2:ℝ),← pow_succ',← Real.rpow_mul_natCast hn.le,mul_assoc,
    ← Real.rpow_add hn]
  have h₀ : 2 ≤ N := by
    have hh := Real.rpow_le_self_of_one_le h.ready.large (by norm_num : (1/2:ℝ) ≤ 1)
    linarith only [hh,h.size]
  exact (mul_le_of_le_one_right zero_le_two (Real.rpow_le_one_of_one_le_of_nonpos
    h.ready.large (by norm_num;linarith only [h.short]))).trans h₀

end Critical.Tangent.Radii

namespace Critical.Tangent.Match
open Filter Set Topology
set_option maxHeartbeats 320000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f b : Row E} {C d N g K a w : ℝ}

structure Leading (f b : Row E) (C d N g K : ℝ) : Prop where
  mass : |f (0,1,0,0)+1| ≤ 1/20
  response : ∀ w, |w| ≤ (2+C)*(g^2)^2 → |f (1,0,w,0)| ≤ C*K^2
  covariance : ∀ a w, |a| ≤ 2*C*K^2 → |w| ≤ (2+C)*(g^2)^2 → f (1,a,w,0) = 0 →
    |b (1,a,w,0)-(w+d*(g^2)^2)| ≤ C*(g^2)^2*N^(-1/50:ℝ)

namespace Leading
variable (h : Leading f b C d N g K)
include h

theorem localized (hw : |w| ≤ (2+C)*(g^2)^2) (hm : f (1,a,w,0) = 0) :
    |a| ≤ 2*C*K^2 := by
  rw [shift] at hm
  have he := congrArg abs (eq_neg_of_add_eq_zero_right hm)
  rw [abs_mul,abs_neg] at he
  have hl : 1/2 ≤ |f (0,1,0,0)| := by
    linarith only [(abs_le.mp h.mass).2,neg_le_abs (f (0,1,0,0))]
  linarith only [he,mul_le_mul_of_nonneg_left hl (abs_nonneg a),h.response w hw]

theorem estimates (hd : |d| ≤ C) (hK : 2*C*K^2 ≤ N) : Estimates f b C d N g :=
  ⟨hd,h.mass,fun w hw => (h.response w hw).trans (by linarith only [hK]),
    fun a w _ hw hm => h.covariance a w (h.localized hw hm) hw hm⟩

end Leading
end Critical.Tangent.Match
