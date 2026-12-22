import PaperAlignment.CommonPrescribedSensor

/-! The volume and inverse factors at the terminal scale cost six
powers of the inverse radius. Any fixed polynomial test height is
allowed, including the exponent 70 in the pointwise argument. -/
noncomputable section
namespace Critical.Shield.Prescribed.Exposure
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open scoped FixedMass NNReal InnerProductSpace
local instance commonPrescribedGainFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

theorem terminal_gain {C E : ℝ} (hC : 0 ≤ C) (hE : 0 ≤ E) (d k : ℕ) :
    ∀ᶠ n in atTop, ∀ {α s : ℝ}, α ≤ 1/100 → s ≤ α*n →
      ∀ {f : UnitTorusL2}, ‖f‖ ≤ E →
      Scalar.price (time s) ((n^d)⁻¹) f *
        (C*n^k * Real.exp (2*s) * Real.exp (-(1-α)/4*n)) ≤ Real.exp (-n/10) := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(d*2+k):ℝ)
    (1/16) (by norm_num)).const_mul (16*E^2*C)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (ge_mem_nhds (show (0:ℝ) < 1 by norm_num)),
    eventually_ge_atTop (0:ℝ)] with n hu hn
  rw [Real.rpow_natCast] at hu
  intro α s hα hs f hf
  have he : 4 / time s = 4 * (Real.exp s)^2 := by
    rw [time,Real.exp_neg,inv_pow,div_inv_eq_mul]
  have hw : 6*s + -(1-α)/4*n ≤ -(1/16)*n + (-n/10) := by
    linarith only [hs,mul_le_mul_of_nonneg_right hα hn,hn]
  calc
    _ = 16*‖f‖^2*C * n^(d*2+k) * Real.exp (6*s + -(1-α)/4*n) := by
      rw [Scalar.price, inv_inv, he, pow_add, pow_mul,
        Real.exp_add (6*s),show 6*s = (s+s)+(s+s)+2*s by ring,
        Real.exp_add _ (2*s),Real.exp_add (s+s),Real.exp_add s s,
        show Real.exp (2*s) = Real.exp s * Real.exp s by rw [two_mul,Real.exp_add]]
      ring
    _ ≤ 16*E^2*C * n^(d*2+k) * Real.exp (-(1/16)*n + (-n/10)) := by gcongr
    _ = 16*E^2*C * (n^(d*2+k) * Real.exp (-(1/16)*n)) * Real.exp (-n/10) := by
      rw [Real.exp_add];ring
    _ ≤ Real.exp (-n/10) := (mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le).trans_eq (one_mul _)

#print axioms terminal_gain
end Critical.Shield.Prescribed.Exposure
