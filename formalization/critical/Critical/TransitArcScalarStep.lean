import Critical.TransitArcScalarRate

noncomputable section
namespace Critical.Tangent.Cubic.Feed
open Origin LinearFlow Set
set_option maxHeartbeats 320000

variable {N K d e b v R₀ R₁ r t : ℝ}
local notation "H" => Origin.root N

namespace Scalar

theorem rate_price (hn : Wide N) (hk : 2*K^5 ≤ (H)^2)
    (h : Range K N d e b) (v : ℝ)
    (h₀ : |R₀|+|R₁| ≤ residual N r t) :
    |rate d e b v R₀ R₁ / N| ≤ driftRate N (1+|clock N d e b v|) r t := by
  have hp := zero_lt_one.trans_le hn.1
  have hh : 0 < H := by linarith only [hn.2.1]
  have hK := zero_lt_one.trans_le h.large
  refine (affine hp h v R₀ R₁).trans ?_
  refine le_trans (b:=(H)^2*(1+|clock N d e b v|)*N*residual N r t) ?_ ?_
  · gcongr
  rw [driftRate,driftScale,residual]
  exact le_of_eq (by field_simp;ring)

def Riccati (K N d e r : ℝ) (b v : ℝ → ℝ) (t : ℝ) : Prop :=
  Range K N d e (b t) ∧ ∃ R₀ R₁,
    HasDerivAt b (d*b t^2 + R₀) t ∧
    HasDerivAt v (2*d*b t*v t + e*b t^2 + R₁) t ∧
    |R₀|+|R₁| ≤ residual N r t

theorem Riccati.control {b v : ℝ → ℝ} (h : Riccati K N d e r b v t)
    (hn : Wide N) (hk : 2*K^5 ≤ (H)^2) :
    let f u := clock N d e (b u) (v u)
    HasDerivAt f (deriv f t) t ∧ ‖deriv f t‖ ≤ driftRate N (1+‖f t‖) r t := by
  intro f
  obtain ⟨hb,R₀,R₁,h₀,h₁,h₂⟩ := h
  have ha : HasDerivAt f (rate d e (b t) (v t) R₀ R₁ / N) t :=
    (variation_deriv hb.positive hb.regular h₀ h₁).div_const _
  rw [ha.deriv,Real.norm_eq_abs,Real.norm_eq_abs]
  exact ⟨ha,rate_price hn hk hb _ h₂⟩

end Scalar
end Critical.Tangent.Cubic.Feed
