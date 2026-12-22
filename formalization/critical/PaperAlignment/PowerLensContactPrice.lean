import PaperAlignment.PowerLensContactCost

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board
open PAM4D FixedMass MeasureTheory Filter Set Critical.Tangent.Even
open scoped ENNReal
set_option Elab.async false
set_option maxHeartbeats 1500000

theorem contact_price (a v : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    ∀ᶠ A : ℝ in atTop, ∀ {H D : ℝ}, 0 ≤ H → 0 ≤ D → D ≤ Real.exp A*H →
      A^(-(128*((a:ℝ)+v+3))/128)*(A^a*H+Real.exp (-3*A)*D) +
        Real.exp (-(256*(c+4))*A/256)*(Real.exp (c*A)*D+Real.exp (-3*A)*D) +
        Real.exp (-3*A)*D ≤ (A^v)⁻¹*H := by
  filter_upwards [eventually_ge_atTop (4:ℝ),Cloud.eventual_half
    (by norm_num : (0:ℝ)<2) (v+2)] with A hA he
  intro H D hH hD hd
  have ha : 1 ≤ A := by linarith
  have ha' : 0 < A := by linarith
  have hu : Real.exp (-3*A)*D ≤ Real.exp (-2*A)*H := by
    refine le_trans (mul_le_mul_of_nonneg_left hd (Real.exp_pos _).le) ?_
    rw [←mul_assoc,←Real.exp_add]
    exact le_of_eq (by ring_nf)
  have he₁ : Real.exp (-2*A)*H ≤ ((A^(v+2))⁻¹/2)*H := by
    have hu := mul_le_mul_of_nonneg_right he hH
    rw [Real.rpow_neg ha'.le,show (v:ℝ)+2 = ((v+2:ℕ):ℝ) by norm_num, Real.rpow_natCast] at hu
    exact hu
  have hv : Real.exp (-3*A)*D ≤ A^a*H :=
    hu.trans (mul_le_mul_of_nonneg_right ((Real.exp_le_one_iff.mpr (by linarith)).trans
      (one_le_pow₀ ha)) hH)
  have hf : Real.exp (-3*A)*D ≤ Real.exp (c*A)*D :=
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith only [hc,ha'])) hD
  have h₁ : A^(-(128*((a:ℝ)+v+3))/128)*(A^a*H+Real.exp (-3*A)*D) ≤
      2*(A^(v+3))⁻¹*H := by
    refine le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hv) (by positivity)) ?_
    rw [show -(128*((a:ℝ)+v+3))/128 = -((↑(a+(v+3)):ℝ)) by push_cast; ring,
      Real.rpow_neg ha'.le,Real.rpow_natCast,pow_add]
    rw [mul_inv]
    have heq : A^a*(A^a)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
    exact le_of_eq (by
      calc
        _ = (A^a*(A^a)⁻¹)*(2*(A^(v+3))⁻¹*H) := by ring
        _ = _ := by rw [heq,one_mul])
  have h₂ : Real.exp (-(256*(c+4))*A/256)*(Real.exp (c*A)*D+Real.exp (-3*A)*D) ≤
      2*(((A^(v+2))⁻¹/2)*H) := by
    rw [two_mul,mul_add]
    have hm : Real.exp (-(256*(c+4))*A/256)*(Real.exp (c*A)*D) ≤ ((A^(v+2))⁻¹/2)*H := by
      rw [←mul_assoc,←Real.exp_add]
      refine le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hD) (hu.trans he₁)
      linarith
    exact add_le_add hm ((mul_le_mul_of_nonneg_left hf (Real.exp_pos _).le).trans hm)
  refine le_trans (add_le_add (add_le_add h₁ h₂) (hu.trans he₁)) ?_
  have hj (j : ℕ) (hj : j ≠ 0) : (A^(v+j))⁻¹*H ≤ (A^v)⁻¹/4*H := by
    refine mul_le_mul_of_nonneg_right ?_ hH
    rw [pow_add,mul_inv,div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) (hA.trans (le_self_pow₀ ha hj))) (by positivity)
  linarith only [hj 2 (by decide),hj 3 (by decide),show 0 ≤ (A^v)⁻¹*H by positivity]

end Critical.Shield.Method.Vary.Gauge.Board
end

