import Critical.LoopInstant

/-! Exact Poisson representation after scaling and both frequency
shifts, before making a small-radius approximation. -/
noncomputable section
namespace Critical.TwoLoop.Return.Difference
open Filter MeasureTheory Set FixedMass PAM4D Modes
open scoped Topology ComplexConjugate
set_option maxHeartbeats 320000
local notation "I" => Grid 4
local notation "X" => Coordinates 4
variable {t τ η ε L ℓ C N T : ℝ} {Q : KineticMatrix} {k d : I}

variable (m : UnitTorusMollifier)
def spatialDiff (L t : ℝ) (d : I) (x : X) :=
  L^2*(2-2*tone L d x) * massive L t x / ((4*Real.pi)^2*t)

private theorem heat_rescale (hL : 0 < L) (t : ℝ) (k : I) :
    L⁻¹^2 * freeHeatSymbol (L⁻¹^2*t) (matrixSymbol 1 k) =
      (L^2 * Real.exp (-t/L^2)) * multiplier L t k := by
  rw [matrixSymbol_one,freeHeatSymbol,neg_mul,mul_right_comm (L⁻¹^2),← level_scale,
    level,multiplier,show -((1/L^2+squareSum (periodicFrequency L k))*t) =
      -t/L^2 + -t*squareSum (periodicFrequency L k) by ring,Real.exp_add]
  field_simp
  ring

theorem physical_wave (hL : 0 < L) (ht : 0 < t) (d : I)
    (hi : Summable (fun k => |change m L⁻¹ k|)) :
    instant m L d t = ∫ x, velocity (pair m) x * spatialDiff L t d x := by
  let c := L^2 * Real.exp (-t/L^2)
  have he (k : I) : instantTerm m L d k t =
      c * ((2*multiplier L t k - multiplier L t (k+d)-multiplier L t (k-d)) *
        change m L⁻¹ k) := by
    unfold instantTerm heat c
    rw [mul_sub,mul_sub,mul_left_comm _ (2:ℝ),heat_rescale hL,heat_rescale hL,heat_rescale hL]
    ring
  have hb (k : I) : |multiplier L t k| ≤ L⁻¹^4 := by
    rw [abs_of_pos (multiplier_pos hL _ _),multiplier]
    exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) (squareSum_nonneg _)))
  unfold instant
  simp_rw [he]
  rw [tsum_mul_left,move_sum (summable_abs_iff.mp hi) hb]
  change c * (∑' k, multiplier L t k * shift m L d k) = _
  rw [(shift_sum m hL ht d).tsum_eq,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  unfold c increment spatialDiff massive period
  field_simp [Real.pi_ne_zero]
  ring

end Critical.TwoLoop.Return.Difference
