import Critical.LoopPhysicalWave
import Critical.LoopScalePrimitive
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Quadratic Taylor approximation and removal of the noncentral
images on the truncated heat-time interval. -/
noncomputable section
namespace Critical.TwoLoop.Return.Difference
open Filter MeasureTheory Set FixedMass PAM4D Modes
open scoped Topology ComplexConjugate
set_option maxHeartbeats 320000
local notation "I" => Grid 4
local notation "X" => Coordinates 4
variable {t τ η ε L ℓ C N T : ℝ} {Q : KineticMatrix} {k d : I}

private theorem sin_lower {u : ℝ} (hu : 0 ≤ u) : u^2 - Real.sin u ^ 2 ≤ u^4 := by
  rcases hu.eq_or_lt with rfl | hu
  · norm_num
  by_cases h : u ≤ 1
  · have hs := mul_le_mul_of_nonneg_left (Real.sin_gt_sub_cube hu h).le hu.le
    linarith only [hs,sq_nonneg (u-Real.sin u),show 0 ≤ u^4 by positivity]
  exact (sub_le_self _ (sq_nonneg _)).trans (pow_le_pow_right₀ (le_of_not_ge h)
    (by decide : 2 ≤ 4))

theorem cosine_error (u : ℝ) : |2-2*Real.cos u-u^2| ≤ u^4 := by
  have hh : 2-2*Real.cos u = 4*Real.sin (u/2)^2 := by
    have hc := Real.cos_two_mul' (u/2)
    rw [two_mul,add_halves] at hc
    linarith only [hc,Real.sin_sq_add_cos_sq (u/2)]
  rw [abs_of_nonpos (by linarith only [Real.one_sub_sq_div_two_le_cos (x := u)])]
  have hs := sin_lower (abs_nonneg (u/2))
  rw [sq_abs,show |u/2|^4=(u/2)^4 by rw [show 4 = 2*2 from rfl,pow_mul,sq_abs,pow_mul]] at hs
  have he : Real.sin |u/2|^2 = Real.sin (u/2)^2 := by
    rcases le_total 0 (u/2) with h | h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h,Real.sin_neg,neg_sq]
  rw [he] at hs
  linarith only [hh,hs,show 0 ≤ u^4 by positivity]

def amplitude (L : ℝ) (d : I) (x : X) := L^2*(2-2*tone L d x)

theorem amplitude_range (L : ℝ) (d : I) (x : X) :
    0 ≤ amplitude L d x ∧ amplitude L d x ≤ phase d x^2 := by
  have hc : tone L d x ≤ 1 := Real.cos_le_one _
  refine ⟨mul_nonneg (sq_nonneg _) (by linarith only [hc]),?_⟩
  by_cases h : L = 0
  · simp [amplitude,h,sq_nonneg]
  have hh : 2-2*tone L d x ≤ (L⁻¹*phase d x)^2 := by
    unfold tone
    linarith only [Real.one_sub_sq_div_two_le_cos (x := L⁻¹*phase d x)]
  exact (mul_le_mul_of_nonneg_left hh (sq_nonneg L)).trans_eq (by field_simp)

theorem amplitude_error (hL : 0 < L) (d : I) (x : X) :
    |amplitude L d x-phase d x^2| ≤ phase d x^4/L^2 := by
  rw [amplitude,tone,show L^2 * (2-2*Real.cos (L⁻¹*phase d x))-phase d x^2 =
    L^2*(2-2*Real.cos (L⁻¹*phase d x)-(L⁻¹*phase d x)^2) by
      field_simp;ring,
    abs_mul,abs_of_nonneg (sq_nonneg _)]
  exact (mul_le_mul_of_nonneg_left (cosine_error _) (sq_nonneg L)).trans_eq
    (by field_simp;ring)

end Critical.TwoLoop.Return.Difference
