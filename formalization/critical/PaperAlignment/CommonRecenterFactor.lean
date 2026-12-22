import PaperAlignment.CommonRecenterMode

/-! Low frequency coefficients of the free inverse depend uniformly on the measurement matrix. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance commonRecenterFactorUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact
variable {q' : Plan β} {m' : Method q'.setup}
variable {b : Course (Space Ω) m'} {n' t D η : ℝ} {y z : Contact (Space Ω) β}
  {u v : Space Ω → UnitTorusL2}



open MatrixSmoothing
variable {σ A : ℝ} {hσ : 0 < σ} {hu : σ ≤ 1}

variable {f : UnitTorus → UnitTorusL2} {U : Reference y} {V : Reference z} {γ : ℝ}


open RealAxis RealAxis.HeatSymbol LinearFlow LinearFlow.Meter

namespace Reference
variable {G H : KineticMatrix} {ε : ℝ}

theorem symbol_prod {d : ℝ} (ht : 0 < t) (hd : 0 < d) :
    (d + correctionSymbol t d)*(1-Real.exp (-(t*d))) = d := by
  have hh : correctionSymbol t d * (Real.exp (t*d)-1) = d :=
    div_mul_cancel₀ _ (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos ht hd))).ne'
  apply mul_right_cancel₀ (Real.exp_pos (t*d)).ne'
  rw [mul_assoc,sub_mul,one_mul,←Real.exp_add,neg_add_cancel,Real.exp_zero,add_mul,hh]
  ring

theorem symbol_mono {d e : ℝ} (ht : 0 < t) (hd : 0 < d) (he : d ≤ e) :
    d + correctionSymbol t d ≤ e + correctionSymbol t e := by
  have hp := mul_pos ht hd
  have hs : 0 < 1-Real.exp (-(t*d)) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hp))
  have hs' : 0 < 1-Real.exp (-(t*e)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos ht (hd.trans_le he))))
  have h₀ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (t*d-t*e)) (Real.exp_pos (-(t*d))).le
  rw [←Real.exp_add,show t*d-t*e+ -(t*d) = -(t*e) by ring] at h₀
  have h₁ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (t*d)) (Real.exp_pos (-(t*d))).le
  rw [←Real.exp_add,add_neg_cancel,Real.exp_zero] at h₁
  apply le_of_mul_le_mul_right _ (mul_pos hs hs')
  rw [←mul_assoc,symbol_prod ht hd,mul_comm (1-Real.exp (-(t*d))),←mul_assoc,
    symbol_prod ht (hd.trans_le he)]
  linarith only [mul_le_mul_of_nonneg_left h₀ hd.le,mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr he)]

theorem symbol_unit {d e : ℝ} (ht : 0 < t) (hd : 0 < d) (he : 0 < e) :
    |(d + correctionSymbol t d) - (e + correctionSymbol t e)| ≤ |d-e| := by
  rcases le_total d e with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr (symbol_mono ht hd h)),
      abs_of_nonpos (sub_nonpos.mpr h)]
    linarith only [Screen.corr_antitone ht hd h]
  rw [abs_of_nonneg (sub_nonneg.mpr (symbol_mono ht he h)),abs_of_nonneg (sub_nonneg.mpr h)]
  linarith only [Screen.corr_antitone ht he h]

def modeConstant (β : ℝ) (k : Grid 4) :=
  4*frequency k*((2*(2*massiveFrequency 1 k+1))/(β/2) + 1)

theorem symbol_size (hG : matrixCube G (1/8)) (ht : 0 < t) (hu : t ≤ 1) (k : Grid 4) :
    (matrixSymbol G k + correctionSymbol t (matrixSymbol G k))*t ≤
      2*massiveFrequency 1 k+1 := by
  have hp : 0 < matrixSymbol G k := (matrixHeat G hG).pos k
  have hx := (abs_le.mp (hG.bound (by norm_num) k)).2
  have hd := mul_le_mul_of_nonneg_right (correctionSymbol_le_inv_time ht hp) ht.le
  rw [inv_mul_cancel₀ ht.ne'] at hd
  rw [show massiveFrequency 1 k = 1+frequency k from rfl] at hx ⊢
  linarith only [hx,Comparison.frequency_nn k,hd,mul_le_of_le_one_right hp.le hu]

end Reference
end Critical.Shield.Reset
