import Critical.FastMetricJet

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 450000
variable {s t x q h : ℝ}

def corrBend (t x q : ℝ) :=
  (q/x)^2 * correctionSymbol t x * (t*x+t*correctionSymbol t x) *
    (t*x+2*(t*correctionSymbol t x)-2)

theorem corrSlope_factor (hx : 0 < x) (t q : ℝ) :
    corrSlope t x q = (q/x)*correctionSymbol t x*(1-t*x-t*correctionSymbol t x) := by
  rw [corrSlope,correctionSymbol,← mul_div_assoc (q/x) x,div_mul_cancel₀ _ hx.ne']
  ring

theorem corrBend_deriv {f : ℝ → ℝ} (ht : 0 < t) (hx : 0 < f s)
    (hf : HasDerivAt f q s) :
    HasDerivAt (fun u => corrSlope t (f u) q) (corrBend t (f s) q) s := by
  have hc := corrSlope_deriv ht hx hf
  have hz := (hasDerivAt_const s q).div hf hx.ne'
  have hu := ((hasDerivAt_const s (1:ℝ)).sub (hf.const_mul t)).sub (hc.const_mul t)
  have he : (fun u => corrSlope t (f u) q) =ᶠ[𝓝 s]
      fun u => (q/f u)*correctionSymbol t (f u)*(1-t*f u-t*correctionSymbol t (f u)) := by
    filter_upwards [hf.continuousAt.eventually (lt_mem_nhds hx)] with u h
    exact corrSlope_factor h t q
  refine HasDerivAt.congr_of_eventuallyEq ?_ he
  refine HasDerivAt.congr_deriv ((hz.mul hc).mul hu) ?_
  dsimp only
  rw [corrSlope_factor hx,corrBend]
  field_simp
  ring

theorem corrSqCost (ht : 0 < t) (hx : 0 < x) :
    correctionSymbol t x*(2+t*x)^2 ≤ 64/t := by
  have hv : freeHeatSymbol (t/4) x * (2+t*x) ≤ 4 := by
    change Real.exp (-(t/4)*x) * _ ≤ _
    rw [neg_mul, Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)]
    linarith only [Real.add_one_le_exp (t/4*x)]
  rw [sq,← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (corrCost ht hx (m:=x) (by linarith only [hx]))
    (by positivity : 0 ≤ 2+t*x)).trans ?_
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 16/t)).trans_eq (by ring)

theorem corrBend_le (ht : 0 < t) (hx : 0 < x) (hq : |q| ≤ 8*x) :
    |corrBend t x q| ≤ 4096/t := by
  have hc := correctionSymbol_pos ht hx
  have hu : t*correctionSymbol t x ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ ht).mp ((correctionSymbol_le_inv_time ht hx).trans_eq (one_div _).symm)
  have hf : |q/x| ≤ 8 := by rw [abs_div,abs_of_pos hx]; exact (div_le_iff₀ hx).mpr hq
  have hl : |t*x+t*correctionSymbol t x| ≤ 2+t*x := by
    rw [abs_of_pos (by positivity)]; linarith only [hu]
  have hr : |t*x+2*(t*correctionSymbol t x)-2| ≤ 2+t*x := by
    rw [abs_le]
    constructor <;> linarith only [hu,mul_pos ht hc,mul_pos ht hx]
  rw [corrBend,abs_mul,abs_mul,abs_mul,abs_pow,abs_of_pos hc]
  calc
    _ ≤ 8^2 * correctionSymbol t x * (2+t*x) * (2+t*x) :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (abs_nonneg _) hf _) hc.le) hl (abs_nonneg _) (by positivity))
        hr (abs_nonneg _) (by positivity)
    _ = 64 * (correctionSymbol t x*(2+t*x)^2) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (corrSqCost ht hx) (by norm_num : (0:ℝ) ≤ 64)).trans_eq
      (by ring)

end Critical.LinearFlow.Meter
