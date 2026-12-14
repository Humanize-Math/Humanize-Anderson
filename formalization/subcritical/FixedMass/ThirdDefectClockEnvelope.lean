import FixedMass.MeanRemainder

/-! The two time profiles that occur in the third-defect forcing.
The initial covariance transient retains a decreasing envelope. -/

open MeasureTheory
open scoped Interval

noncomputable section
namespace FixedMass

theorem thirdDefect_clockConvolution_le {T X Y : ℝ} (hT : 0 ≤ T) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    (∫ s in (0 : ℝ)..T,Real.exp (-2*(T-s))*(X+Y*Real.exp (-2*s))) ≤
      X/2+Y*Real.exp (-T) := by
  have hW : Continuous (fun s : ℝ ↦ Real.exp (-2*(T-s))) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
  have hEq : (fun s : ℝ ↦ Real.exp (-2*(T-s))*(X+Y*Real.exp (-2*s))) =
      fun s ↦ X*Real.exp (-2*(T-s))+Y*Real.exp (-2*T) := by
    funext s
    have h : Real.exp (-2*(T-s))*Real.exp (-2*s) = Real.exp (-2*T) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [mul_add,mul_comm _ X,mul_left_comm _ Y,h]
  have hXW : Continuous (fun s : ℝ ↦ X*Real.exp (-2*(T-s))) := continuous_const.mul hW
  rw [hEq,intervalIntegral.integral_add (hXW.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  have hM : T*Real.exp (-2*T) ≤ Real.exp (-T) := by
    have hE := Real.add_one_le_exp T
    calc
      _ ≤ Real.exp T*Real.exp (-2*T) :=
        mul_le_mul_of_nonneg_right (by linarith only [hE]) (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  calc
    _ = X*(∫ s in (0 : ℝ)..T,Real.exp (-2*(T-s)))+Y*(T*Real.exp (-2*T)) := by ring
    _ ≤ X*(2:ℝ)⁻¹+Y*Real.exp (-T) :=
      add_le_add (mul_le_mul_of_nonneg_left (integral_exp_decay_le (α := 2) (by norm_num)) hX)
        (mul_le_mul_of_nonneg_left hM hY)
    _ = _ := by ring

theorem thirdDefect_sourceEnvelope_le {s q₁ q₂ q₃ q₄ Z b db τ : ℝ}
    {Q₁ Q₂ Q₃ Q₄ Z₀ Z₁ B D T₀ : ℝ} (hs : 0 ≤ s)
    (hQ₁ : 0 ≤ q₁ ∧ q₁ ≤ Q₁) (hQ₂ : 0 ≤ q₂ ∧ q₂ ≤ Q₂+Z)
    (hQ₃ : 0 ≤ q₃ ∧ q₃ ≤ Q₃) (hQ₄ : q₄ ≤ Q₄)
    (hZ : 0 ≤ Z ∧ Z ≤ Z₀+Z₁*Real.exp (-2*s)) (hZ₀ : 0 ≤ Z₀) (hZ₁ : 0 ≤ Z₁)
    (hB : 0 ≤ b ∧ b ≤ B) (hD : 0 ≤ db ∧ db ≤ D) (hτ : 0 ≤ τ ∧ τ ≤ T₀) (hQ₂₀ : 0 ≤ Q₂) :
    let M := 2*Q₂+3*(Z₀+Z₁)
    q₄+q₁*q₃+Z*(2*q₂+Z)+(τ*b^2+2*b*db) ≤
      Q₄+Q₁*Q₃+Z₀*M+T₀*B^2+2*B*D+(Z₁*M)*Real.exp (-2*s) := by
  intro M
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hI : Z ≤ Z₀+Z₁ := hZ.2.trans (add_le_add_left (mul_le_of_le_one_right hZ₁
    (Real.exp_le_one_iff.mpr (by linarith))) _)
  have hC : 2*q₂+Z ≤ M := by dsimp only [M]; linarith only [hQ₂.2,hI]
  have hZ' := mul_le_mul hZ.2 hC (by linarith only [hQ₂.1,hZ.1]) (hZ.1.trans hZ.2)
  have hB' := mul_le_mul hτ.2 (pow_le_pow_left₀ hB.1 hB.2 2) (sq_nonneg _) (hτ.1.trans hτ.2)
  have hD' := mul_le_mul (mul_le_mul_of_nonneg_left hB.2 (by norm_num : (0:ℝ) ≤ 2)) hD.2 hD.1
    (mul_nonneg (by norm_num) (hB.1.trans hB.2))
  calc
    _ ≤ Q₄+Q₁*Q₃+(Z₀+Z₁*Real.exp (-2*s))*M+(T₀*B^2+2*B*D) :=
      add_le_add (add_le_add (add_le_add hQ₄ (mul_le_mul hQ₁.2 hQ₃.2 hQ₃.1 (hQ₁.1.trans hQ₁.2))) hZ')
        (add_le_add hB' hD')
    _ = _ := by ring

end FixedMass
