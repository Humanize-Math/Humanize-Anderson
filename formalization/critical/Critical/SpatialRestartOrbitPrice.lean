import Critical.SpatialRestartOrbitSlope
noncomputable section
namespace Critical.Tangent.Cubic.Feed.Scalar
open PAM4D FixedMass MeasureTheory Modes Filter Topology Set Origin LinearFlow
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 450000
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol} {W : Channels Ω} {Y : ℝ → Channels Ω}
variable {K A C N σ d e r b v R₀ R₁ E : ℝ} {x L Q : Coordinates.Kinetic}
local notation "H" => Origin.root N
variable {tick : ℕ → ℝ} {i j : ℕ} {y δ : ℝ} {B V : ℕ → ℝ → ℝ}


theorem price_shift (hn : 0 < N) (hd : 0 < d) (hb : 0 < b) :
    rate d e b v R₀ (R₁+E*b^2) / N =
      rate d e b v R₀ R₁ / N - E*(1/d)/N := by
  rw [cancel hn hd hb,cancel hn hd hb]
  field_simp
  ring

theorem rotating_price (hn : Wide N) (hc : RotatingSize N C K A)
    (h : Range C N d e b) (v : ℝ)
    (h₀ : |R₀|+|R₁| ≤ K*residual N r t) (h₁ : |E| ≤ C*A/(H)^2) :
    |rate d e b v R₀ (R₁+E*b^2) / N| ≤
      driftRate N (1+C^2*A+|clock N d e b v|) r t := by
  have hp := zero_lt_one.trans_le hn.1
  have hh : 0 < H := by linarith only [hn.2.1]
  have hC := zero_lt_one.trans_le h.large
  have hA := hc.fee
  have hd := h.positive
  have hb := h.regular
  have he : |rate d e b v R₀ R₁ / N| ≤ driftRate N (1+|clock N d e b v|) r t := by
    refine (affine hp h v R₀ R₁).trans ?_
    have hr : 0 ≤ residual N r t := by unfold residual;positivity
    calc
      _ ≤ 2*C^5*(1+|clock N d e b v|)*N*(K*residual N r t) :=
        mul_le_mul_of_nonneg_left h₀ (by positivity)
      _ = 2*C^5*K*((1+|clock N d e b v|)*N*residual N r t) := by ring
      _ ≤ (H)^2*((1+|clock N d e b v|)*N*residual N r t) :=
        mul_le_mul_of_nonneg_right hc.gain (by positivity)
      _ = _ := by unfold driftRate driftScale residual;field_simp;ring
  have hf : |E*(1/d)/N| ≤ driftRate N (C^2*A) r t := by
    rw [abs_div,abs_of_pos hp,abs_mul,abs_of_pos (by positivity : 0 < 1/d)]
    refine (div_le_div_of_nonneg_right (mul_le_mul h₁ h.inverse
      (by positivity) (by positivity)) hp.le).trans ?_
    rw [driftRate,driftScale,show C*A/(H)^2*C/N=C^2*A/(H)^2*(1/N) by ring]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.exp_pos _).le) (by positivity)
  rw [price_shift hp hd hb]
  exact (abs_sub _ _).trans ((add_le_add he hf).trans_eq (by unfold driftRate driftScale;ring))

theorem Turning.control {b v : ℝ → ℝ} (h : Turning C K A N d e r b v t)
    (hn : Wide N) (hc : RotatingSize N C K A) :
    let f u := clock N d e (b u) (v u)
    HasDerivAt f (deriv f t) t ∧ ‖deriv f t‖ ≤ driftRate N (1+C^2*A+‖f t‖) r t := by
  intro f
  obtain ⟨hb,R₀,R₁,E,h₀,h₁,h₂,h₃⟩ := h
  have ha : HasDerivAt f (rate d e (b t) (v t) R₀ (R₁+E*b t^2) / N) t :=
    (variation_deriv hb.positive hb.regular h₀ h₁).div_const _
  rw [ha.deriv,Real.norm_eq_abs,Real.norm_eq_abs]
  exact ⟨ha,rotating_price hn hc hb _ h₂ h₃⟩

end Critical.Tangent.Cubic.Feed.Scalar

