import PaperAlignment.WaveProbe
import Critical.JointValue

/-! Uniform conditioning for all waves in the retained frequency range. -/
noncomputable section
namespace Critical.Readout.WaveControl
open Filter MeasureTheory Finset FixedMass PAM4D Modes
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance singleWaveFactorFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000


open Waves
theorem heat_lower (R : ℝ) (k : Grid 4) (hw : R^2*(1+frequency k) ≤ 1) :
    R^2 ≤ 2*heat R k := by
  let t := R^2*(1+frequency k)
  have hp : 0 < 1+frequency k := massiveFrequency_pos zero_lt_one k
  have ht : 0 ≤ t := mul_nonneg (sq_nonneg _) hp.le
  have hu : t ≤ 1 := hw
  have he : Real.exp (-t) ≤ (1+t)⁻¹ := by
    rw [Real.exp_neg,inv_eq_one_div,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by positivity : 0 < 1+t)
      (by linarith only [Real.add_one_le_exp t] : 1+t ≤ Real.exp t)
  rw [heat,neg_mul,←mul_div_assoc,le_div_iff₀ hp]
  change t ≤ 2*(1-Real.exp (-t))
  have hh : (1+t)⁻¹ ≤ 1-t/2 := by
    rw [inv_eq_one_div,div_le_iff₀ (by positivity : 0 < 1+t)]
    nlinarith only [mul_nonneg ht (sub_nonneg.mpr hu)]
  linarith only [he,hh]

variable {c : ℝ} (s : Schedule c) (i : ℕ)

theorem factor (k : Grid 4) (hw : (s.d i)^2*(1+frequency k) ≤ 1) :
    0 < heat (s.d i) k ∧ (heat (s.d i) k)⁻¹ ≤ 2*(s.data i).K⁻¹ := by
  have h := heat_lower (s.d i) k hw
  have hp := sq_pos_of_pos (s.hd i)
  have hk : 0 < (s.data i).K := by
    rw [s.K_formula]
    exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hp))
  have hu : (s.data i).K ≤ (s.d i)^2 := by
    rw [s.K_formula]
    linarith only [Real.add_one_le_exp (-((s.d i)^2))]
  have hh : 0 < heat (s.d i) k := by linarith
  refine ⟨hh,?_⟩
  rw [inv_eq_one_div,←div_eq_mul_inv,div_le_div_iff₀ hh hk]
  linarith

theorem charge (k : Grid 4) (hs : (s.d i)^2 ≤ 1/2)
    (hw : (s.d i)^2*(3/2*frequency k) ≤ 1/8) :
    0 < heat (s.d i) k ∧
    (heat (s.d i) k)⁻¹ ^ 2 * Real.exp ((s.r i)^2*(1+frequency k)) ≤
      4*Real.exp 1*((s.data i).K⁻¹)^2 ∧
    2*Real.exp ((s.r i)^2*(1+frequency k/2)) / (heat (s.d i) k * heat (s.d i) 0) ≤
      8*Real.exp 1*((s.data i).K⁻¹)^2 := by
  have hu : (s.d i)^2*(1+frequency k) ≤ 1 := by linarith only [hs,hw]
  have hv : (s.d i)^2*(1+frequency 0) ≤ 1 := by
    rw [show frequency 0 = 0 by simp [frequency,gridPoint]]
    linarith only [hs]
  obtain ⟨ha,hb⟩ := factor s i k hu
  obtain ⟨hc,hd⟩ := factor s i 0 hv
  have h₁ : (s.r i)^2*(1+frequency k) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (by linarith only [s.sep i,sq_nonneg (s.r i)] : (s.r i)^2 ≤ (s.d i)^2)
      (massiveFrequency_pos zero_lt_one k).le).trans hu
  have h₂ : (s.r i)^2*(1+frequency k/2) ≤ 1 := by
    linarith only [h₁,s.sep i,hs]
  refine ⟨ha,?_,?_⟩
  · exact (mul_le_mul (pow_le_pow_left₀ (inv_pos.mpr ha).le hb 2) (Real.exp_le_exp.mpr h₁)
      (Real.exp_pos _).le (sq_nonneg _)).trans_eq (by ring)
  rw [div_eq_mul_inv,mul_inv]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h₂) (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul hb hd (inv_pos.mpr hc).le ((inv_pos.mpr ha).le.trans hb))
      (by positivity) (by positivity)).trans_eq (by ring)

end Critical.Readout.WaveControl
