import Critical.TransitArcGreenLayout
import Critical.CollarAnnulus

noncomputable section
namespace Critical.Collar
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance arcGreenRadiiFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 370000


namespace Profile
variable {A b r T u : ℝ}

theorem finer (hA : 1 ≤ A) (hb : 0 < b) (_ht : 0 < u) (hs : T ≤ b^2) (hu : A^24*u < T) :
    Real.sqrt u ≤ b/A^12 := by
  have ha := zero_lt_one.trans_le hA
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  rw [div_pow,le_div_iff₀ (by positivity),←pow_mul,mul_comm]
  exact hu.le.trans hs

theorem lengths (hA : 16 ≤ A) (hπ : 2*Real.pi < A) (hl : layouts.choose ≤ A)
    (hb : 0 < b) (hu : b ≤ 1) (ht : 0 < T) (ht' : b^2 ≤ 2*T) :
    layouts.choose*(b/A^10) ≤ b/A^9 ∧ b/A^9 ≤ 1 ∧
    14*(b/A^9)+Real.sqrt T ≤ A^2*Real.sqrt T ∧
    2*Real.pi*(b/A^10) < b/A^9 ∧
    16*(b/A^9) ≤ b/A^8 ∧
    (A⁻¹)^20*b^2 = (b/A^10)^2 ∧
    (b/A^10)^2 ≤ (A⁻¹)^12*b^2 ∧
    (b/A^10)^2 ≤ (b/A^8)^2 ∧
    (b/A^10)^2 < T := by
  have ha : 1 ≤ A := by linarith only [hA]
  have hp := zero_lt_one.trans_le ha
  have hv : b/A^9 ≤ b := div_le_self hb.le (one_le_pow₀ ha)
  have he : b ≤ 2*Real.sqrt T := by
    nlinarith only [ht',ht,Real.sq_sqrt ht.le,hb,Real.sqrt_nonneg T]
  have h₁ : A*(b/A^10) = b/A^9 := by rw [pow_succ A 9];field_simp;ring
  have h₂ : A*(b/A^9) = b/A^8 := by rw [pow_succ A 8];field_simp;ring
  have h₃ : (A⁻¹)^20*b^2 = (b/A^10)^2 := by rw [inv_pow,div_pow,←pow_mul,div_eq_inv_mul]
  refine ⟨(mul_le_mul_of_nonneg_right hl (by positivity)).trans_eq h₁,hv.trans hu,?_,?_,
    (mul_le_mul_of_nonneg_right hA (by positivity)).trans_eq h₂,h₃,?_,?_,?_⟩
  · have hx : 29 ≤ A^2 := by nlinarith only [hA]
    linarith only [he,hv,mul_le_mul_of_nonneg_right hx (Real.sqrt_nonneg T)]
  · exact (mul_lt_mul_of_pos_right hπ
      (by positivity)).trans_eq h₁
  · rw [←h₃]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by positivity)
      (inv_le_one_of_one_le₀ ha) (by decide)) (sq_nonneg _)
  · exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left hb.le
      (by positivity) (pow_le_pow_right₀ ha (by decide))) _
  · rw [div_pow,←pow_mul,div_lt_iff₀ (by positivity)]
    have hd : 2 < A^(10*2) := (by linarith only [hA] : 2 < A).trans_le (le_self_pow₀ ha (by decide))
    rw [mul_comm (2:ℝ)] at ht'
    exact ht'.trans_lt (mul_lt_mul_of_pos_left hd ht)

end Profile
end Critical.Collar
