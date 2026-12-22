import Critical.ContactQuarterTail
import Critical.JointOffPolar

/-! Polarization in a common ball for two complex test vectors.
The estimates apply to the real and imaginary parts separately. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Collar
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set
open scoped FixedMass Topology InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 470000

variable {a : RealAxis.HeatSymbol} {d : Kinetic} {w δ R κ C γ ε M : ℝ} {x : UnitTorus}
  {f g : UnitTorusL2}

local notation "ψ" => Decay.shell x w κ (48*(R*w))
local notation "S" => testing (48*(R*w)) x

private theorem reading (hd : 0 < δ)
    (p : Medium a d (w^2) δ) (hp : p.Localize κ)
    (hf : ‖Decay.weight ψ f‖ ≤ M) (hg : ‖Decay.weight ψ g‖ ≤ M) :
    |(⟪p.step.R f,g⟫_ℂ).re/w^2 - polarized a (ham p) w δ S f g| ≤ 2*(2*M)^2/δ := by
  apply p.polarize hd (by positivity)
  · apply hp x (48*(R*w))
    rw [map_add]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans
        ((add_le_add hf hg).trans_eq (two_mul _).symm)) 2) (by norm_num)) hd.le
  · apply hp x (48*(R*w))
    rw [map_sub]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
        ((add_le_add hf hg).trans_eq (two_mul _).symm)) 2) (by norm_num)) hd.le

private theorem real_part (hw : 0 < w) (hd : 0 < δ) (he : 0 ≤ ε)
    (p q : Medium a d (w^2) δ) (hp : p.Localize κ) (hq : q.Localize κ)
    (hh : FormError (ham p) (ham q) (w^2) ε S)
    (hf : ‖Decay.weight ψ f‖ ≤ M) (hg : ‖Decay.weight ψ g‖ ≤ M)
    (h₁ : ‖f‖ ≤ C) (h₂ : ‖g‖ ≤ C) :
    |(⟪p.step.R f,g⟫_ℂ - ⟪q.step.R f,g⟫_ℂ).re| ≤
      (4*(2*M)^2/δ + 8*ε*C^2/δ^2)*w^2 := by
  have ht := polar_stable hd hw he p.step.lower q.step.lower hh f g h₁ h₂
  have hu := reading hd p hp hf hg
  have hv := reading hd q hq hf hg
  rw [← div_le_iff₀ (sq_pos_of_pos hw)]
  conv_lhs => rhs; rw [← abs_of_pos (sq_pos_of_pos hw)]
  rw [← abs_div,Complex.sub_re,sub_div]
  unfold ham at hu hv
  rw [abs_le] at ht hu hv ⊢
  rw [show 4*(2*M)^2/δ = 2*(2*M)^2/δ + 2*(2*M)^2/δ by ring]
  constructor <;> linarith only [ht.1,ht.2,hu.1,hu.2,hv.1,hv.2]

theorem complex_response (hw : 0 < w) (hd : 0 < δ) (he : 0 ≤ ε)
    (p q : Medium a d (w^2) δ) (hp : p.Localize κ) (hq : q.Localize κ)
    (hh : FormError (ham p) (ham q) (w^2) ε S)
    (hf : ‖Decay.weight ψ f‖ ≤ M) (hg : ‖Decay.weight ψ g‖ ≤ M)
    (h₁ : ‖f‖ ≤ C) (h₂ : ‖g‖ ≤ C) :
    ‖⟪p.step.R f,g⟫_ℂ - ⟪q.step.R f,g⟫_ℂ‖ ≤
      2*((4*(2*M)^2/δ + 8*ε*C^2/δ^2)*w^2) := by
  have hu := real_part hw hd he p q hp hq hh hf hg h₁ h₂
  have hv := real_part (g := -Complex.I • g) hw hd he p q hp hq hh hf
    (by rw [map_smul,norm_smul,norm_neg,Complex.norm_I,one_mul]; exact hg)
    h₁ (by rw [norm_smul,norm_neg,Complex.norm_I,one_mul]; exact h₂)
  rw [inner_smul_right,inner_smul_right,← mul_sub,neg_mul,Complex.neg_re,
    Complex.I_mul_re,neg_neg] at hv
  rw [two_mul]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add hu hv)

end Critical.Shield.Alarm.OffBall.Collar
