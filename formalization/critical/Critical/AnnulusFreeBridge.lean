import Critical.AnnulusFreeProduct
import Critical.AnnulusFreeUnheat

/-! The free bridge keeps the physical reference tensor.  Its pole at
the old heat scale is cancelled by the constant-mode normalization. -/
noncomputable section
namespace Critical.Tangent.FreeSum.Weight
open PAM4D FixedMass MeasureTheory RealAxis
open scoped ENNReal FixedMass InnerProductSpace ComplexConjugate
local instance annularMeshBridgeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 480000

variable {s t : ℝ} (ht : 0 < t) (h : 2*t ≤ s) (hu : s ≤ 1) (a : HeatSymbol)

theorem ratio_nonneg {x : ℝ} (hs : 0 < s) (ht : 0 < t) (hx : 0 < x) :
    0 < cutoffGreenSymbol s x / cutoffGreenSymbol t x :=
  div_pos (cutoffGreenSymbol_pos hs hx) (cutoffGreenSymbol_pos ht hx)

theorem ratio_flip {x : ℝ} (ht : 0 < t) (hx : 0 < x) :
    cutoffGreenSymbol s x / cutoffGreenSymbol t x =
      cutoffGreenSymbol s x * (x + correctionSymbol t x) := by
  rw [div_eq_iff (cutoffGreenSymbol_pos ht hx).ne',mul_assoc,mul_comm (x+_),
    cutoffGreenSymbol_mul_regularized ht hx,mul_one]

include ht h hu in
theorem ratio_bill {x : ℝ} (hx : 0 < x) :
    (cutoffGreenSymbol t 1 / cutoffGreenSymbol s 1) *
      (cutoffGreenSymbol s x / cutoffGreenSymbol t x) ≤ 4 := by
  have hs : 0 < s := by linarith
  have h₁ : cutoffGreenSymbol t 1 / cutoffGreenSymbol s 1 ≤ t*(2/s) := by
    rw [ratio_flip hs zero_lt_one]
    have hc : 1+correctionSymbol s 1 ≤ 2/s := by
      have := correctionSymbol_le_inv_time hs zero_lt_one
      rw [← one_div] at this
      linarith only [this,(div_le_div_iff_of_pos_right hs).mpr hu,div_self hs.ne',
        show (2:ℝ)/s = 1/s+1/s by ring]
    exact mul_le_mul (cutoffGreenSymbol_le_time zero_lt_one) hc
      (add_pos zero_lt_one (correctionSymbol_pos hs zero_lt_one)).le ht.le
  have h₂ : cutoffGreenSymbol s x / cutoffGreenSymbol t x ≤ 2*s/t := by
    rw [ratio_flip ht hx,mul_add]
    have ha := mul_le_mul (cutoffGreenSymbol_le_time (τ:=s) hx)
      (correctionSymbol_le_inv_time ht hx) (correctionSymbol_pos ht hx).le hs.le
    have hc := cutoffGreenSymbol_mul_regularized hs hx
    rw [mul_add] at hc
    have hp := mul_pos (cutoffGreenSymbol_pos hs hx) (correctionSymbol_pos hs hx)
    rw [← div_eq_mul_inv] at ha
    linarith only [ha,hc,hp,(one_le_div ht).mpr (show t ≤ s by linarith),
      show 2*s/t = s/t+s/t by ring]
  exact (mul_le_mul h₁ h₂ (ratio_nonneg hs ht hx).le (by positivity)).trans_eq (by field_simp; ring)

def price (s t x : ℝ) :=
  (cutoffGreenSymbol t 1 / cutoffGreenSymbol s 1)*(cutoffGreenSymbol s x / cutoffGreenSymbol t x)

include ht h hu in
theorem price_bound (k : Grid 4) : ‖(price s t (a.ω k) : ℂ)‖ ≤ 4 := by
  have hs : 0 < s := by linarith
  rw [Complex.norm_real,Real.norm_of_nonneg
    (show 0 ≤ price s t (a.ω k) from
      (mul_pos (ratio_nonneg ht hs zero_lt_one) (ratio_nonneg hs ht (a.pos k))).le)]
  exact ratio_bill ht h hu (a.pos k)

def rescale (ht : 0 < t) (h : 2*t ≤ s) (hu : s ≤ 1) (a : HeatSymbol) :=
  torusFourierMultiplier (L:=1) _ (by norm_num : (0:ℝ) ≤ 4) (price_bound ht h hu a)

theorem rescale_norm : ‖rescale ht h hu a‖ ≤ 4 := torusFourierMultiplier_norm_le _ _ _

theorem rescale_heat {b : ℝ} (hb : 0 ≤ b) (v : UnitTorusL2) :
    torusFourierHeat b hb (rescale ht h hu a v) =
      rescale ht h hu a (torusFourierHeat b hb v) := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  unfold rescale
  rw [torusFourierHeat_repr,torusFourierMultiplier_repr,torusFourierMultiplier_repr,
    torusFourierHeat_repr,mul_left_comm]

end Critical.Tangent.FreeSum.Weight
