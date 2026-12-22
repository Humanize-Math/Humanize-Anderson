import PaperAlignment.CommonComplete

/-! A comparison of measurement matrices in the original matrix cube.
The reference can be changed without resampling the potential. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open RealAxis RealAxis.HeatSymbol Trajectory.FirstContact
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {G H : KineticMatrix} {ε t : ℝ}

private theorem one_sided_symbol {x y : ℝ} (ht : 0 < t) (hx : 0 < x) (hy : 0 < y)
    (he : 0 ≤ ε) (hh : (1-8*ε)*y ≤ x) :
    correctionSymbol t x - correctionSymbol t y ≤ 128*ε/t := by
  by_cases hu : 1/16 ≤ ε
  · have hh := correctionSymbol_pos ht hy
    refine (sub_le_self _ hh.le).trans ((correctionSymbol_le_inv_time ht hx).trans ?_)
    rw [← one_div]
    exact div_le_div_of_nonneg_right (by linarith only [hu]) ht.le
  let c := 1-8*ε
  have hc : 1/2 ≤ c := by unfold c; linarith only [hu]
  have hc' : c ≤ 1 := by unfold c; linarith only [he]
  have h₀ : 0 < c := lt_of_lt_of_le (by norm_num) hc
  have h₁ := mul_le_of_le_one_right ht.le hc'
  have hs := mul_pos ht h₀
  refine (sub_le_sub (Screen.corr_rescale ht hy h₀ hc' hh) le_rfl).trans ?_
  have h := correctionSymbol_norm_sub_le hy hs le_rfl h₁
  rw [Real.norm_eq_abs, Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr h₁)] at h
  refine ((le_abs_self _).trans h).trans ?_
  rw [show -(t*c-t)=t*(8*ε) by unfold c; ring]
  refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num)
    (by positivity) (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left hc ht.le) 2)) (by positivity)).trans_eq ?_
  field_simp
  ring

theorem matrix_measurement (hG : matrixCube G (1/8)) (hH : matrixCube H (1/8))
    (ht : 0 < t) (he : 0 ≤ ε) (hd : ∀ i j, |G i j - H i j| ≤ ε) :
    ‖Screen.corr (matrixHeat G hG) t - Screen.corr (matrixHeat H hH) t‖ ≤ 128*ε/t := by
  let a := matrixHeat G hG
  let b := matrixHeat H hH
  let c (k : Grid 4) : ℂ := ↑(correctionSymbol t (a.ω k) - correctionSymbol t (b.ω k))
  have hc : 0 ≤ 128*ε/t := by positivity
  have hb (k) : ‖c k‖ ≤ 128*ε/t := by
    have hl (G : KineticMatrix) (hG : matrixCube G (1/8)) : frequency k ≤ 2*matrixSymbol G k := by
      have hh := (abs_le.mp (hG.bound (by norm_num) k)).1
      rw [show massiveFrequency 1 k = 1+frequency k from rfl] at hh
      linarith only [hh]
    have h := abs_le.mp (matrixSymbol_change he hd k)
    rw [show c k = ↑(correctionSymbol t (a.ω k) - correctionSymbol t (b.ω k)) from rfl,
      Complex.norm_real,Real.norm_eq_abs]
    refine abs_sub_le_iff.mpr ⟨one_sided_symbol ht (a.pos k) (b.pos k) he ?_,
      one_sided_symbol ht (b.pos k) (a.pos k) he ?_⟩
    · change (1-8*ε)*matrixSymbol H k ≤ matrixSymbol G k
      linarith only [h.1,mul_le_mul_of_nonneg_left (hl H hH) he]
    · change (1-8*ε)*matrixSymbol G k ≤ matrixSymbol H k
      linarith only [h.2,mul_le_mul_of_nonneg_left (hl G hG) he]
  have hh : Screen.corr a t - Screen.corr b t = torusFourierMultiplier c hc hb := by
    ext u : 1
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    simp only [ContinuousLinearMap.sub_apply,map_sub,lp.coeFn_sub,Pi.sub_apply,
      torusFourierMultiplier_repr,Screen.corr_repr a ht,Screen.corr_repr b ht,c,
      Complex.ofReal_sub,sub_mul]
  change ‖Screen.corr a t - Screen.corr b t‖ ≤ _
  rw [hh]
  exact torusFourierMultiplier_norm_le _ _ _

end Critical.Shield.Reset
