import PaperAlignment.WaveAverageReference
import PaperAlignment.WaveAverageInverse

/-! The free Green multiplier changes between recorded and measuring
matrices. Its ratio differs from one by O(S |p|²), including at zero. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

open Trajectory.FirstContact
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {β : ℝ} {y : Contact (Space Ω) β}
open Waves Waves.Kernel
namespace Reference

open LinearFlow LinearFlow.Meter
variable {G₁ : KineticMatrix} {n : ℕ} (v : Reference y)
local notation "e₀" => torusOperatorMode 1

def base (y : Contact (Space Ω) β) (p : Grid 4) :=
  cutoffGreenSymbol y.S (y.a.ω p)

def ratioAt (y : Contact (Space Ω) β) (p : Grid 4) :=
  coefficient y.S 1 p * base y p

theorem base_pos (p : Grid 4) : 0 < base y p :=
  cutoffGreenSymbol_pos y.positive (y.a.pos p)

theorem base_iso (p : Grid 4) :
    coefficient y.S 1 p = (Waves.heat (Real.exp (-y.s)) p)⁻¹ := by
  have hp := massiveFrequency_pos zero_lt_one p
  have hh := symbol_prod y.positive hp
  have ht : 0 < Waves.heat (Real.exp (-y.s)) p := cutoffGreenSymbol_pos y.positive hp
  apply mul_right_cancel₀ ht.ne'
  rw [inv_mul_cancel₀ ht.ne',coefficient,matrixSymbol_one]
  change (_ + _)*((1-Real.exp (-y.S * massiveFrequency 1 p))/massiveFrequency 1 p) = _
  rw [← mul_div_assoc,neg_mul,hh,div_self hp.ne']

theorem ratio_zero (ha : y.a.ω = matrixSymbol G₁) : ratioAt y 0 = 1 := by
  have hh : y.a.ω 0 = massiveFrequency 1 (0:Grid 4) := by
    rw [ha,← matrixSymbol_one]
    simp [matrixSymbol,matrixForm,periodicFrequency,gridPoint]
  have ht : Waves.heat (Real.exp (-y.s)) 0 = base y 0 := by
    rw [base,hh]
    rfl
  rw [ratioAt,base_iso,ht,inv_mul_cancel₀ (base_pos _).ne']

theorem ratio_error (ha : y.a.ω = matrixSymbol G₁) (hG : matrixCube G₁ (1/8))
    (p : Grid 4) : |ratioAt y p - 1| ≤ y.S * (frequency p/2) := by
  have hp := y.a.pos p
  have hz : (y.a.ω p + correctionSymbol y.S (y.a.ω p))*base y p = 1 := by
    rw [base,cutoffGreenSymbol,freeHeatSymbol,← mul_div_assoc,neg_mul,symbol_prod y.positive hp,div_self hp.ne']
  have hi : 0 < matrixSymbol 1 p := by rw [matrixSymbol_one];exact massiveFrequency_pos zero_lt_one p
  have hd := symbol_unit y.positive hi hp
  rw [show |matrixSymbol 1 p-y.a.ω p| = |matrixSymbol G₁ p-massiveFrequency 1 p| by
    rw [ha,matrixSymbol_one,abs_sub_comm]] at hd
  have hb : |coefficient y.S 1 p - (y.a.ω p + correctionSymbol y.S (y.a.ω p))| ≤ frequency p/2 :=
    hd.trans ((hG.bound (by norm_num) p).trans_eq (by ring))
  unfold ratioAt
  rw [← hz,← sub_mul,abs_mul,abs_of_pos (base_pos _),mul_comm y.S]
  exact mul_le_mul hb (cutoffGreenSymbol_le_time hp) (base_pos _).le
    ((abs_nonneg _).trans hb)

theorem adjusted_budget (ha : y.a.ω = matrixSymbol G₁) (hG : matrixCube G₁ (1/8))
    (w : Waves.Kernel.Width v.changed) (p : Grid 4) {E : ℝ} (he : 3/2*frequency p ≤ E)
    (hw : y.S*E ≤ 1/8) :
    |ratioAt y p * w.undo p| ≤ 2 ∧
    |(ratioAt y p * w.undo p)^2-1| ≤ 12*y.S*E := by
  have hf : 0 ≤ frequency p := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hn : 0 ≤ E := by linarith
  have ht := y.positive
  have hd := (ratio_error ha hG p).trans
    (mul_le_mul_of_nonneg_left (by linarith : frequency p/2 ≤ E) ht.le)
  have hc : w.t*E ≤ y.S*E := mul_le_mul_of_nonneg_right w.upper hn
  obtain ⟨hu,hh⟩ := w.undo_budget p ((w.shape_upper p).trans he) (by linarith : w.t*E ≤ 1/2)
  have hx : 0 ≤ w.t*w.shape p :=
    mul_nonneg w.pos.le ((div_nonneg hf (by norm_num)).trans (w.shape_lower p))
  have hk : w.t*w.shape p ≤ y.S*E :=
    (mul_le_mul_of_nonneg_left ((w.shape_upper p).trans he) w.pos.le).trans hc
  have hy : 1 ≤ w.undo p := Real.one_le_exp hx
  have hg := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(w.t*w.shape p)))
    (Real.exp_pos (w.t*w.shape p)).le
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at hg
  have hm : |w.undo p-1| ≤ 2*(y.S*E) := by
    rw [abs_of_nonneg (by linarith)]
    have hb := mul_le_mul hk ((le_abs_self _).trans hu) (by linarith : 0 ≤ w.undo p) (by positivity)
    unfold Waves.Kernel.Width.undo at hb ⊢
    linarith only [hg,hb]
  have hd' : |ratioAt y p * w.undo p - 1| ≤ 4*(y.S*E) := by
    rw [show ratioAt y p * w.undo p - 1 = (ratioAt y p-1)*w.undo p + (w.undo p-1) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    exact (add_le_add (mul_le_mul hd hu (abs_nonneg _) (by positivity)) hm).trans_eq (by ring)
  have ha' : |ratioAt y p * w.undo p| ≤ 2 := by
    obtain ⟨hl,hh'⟩ := abs_le.mp hd'
    rw [abs_le]
    constructor <;> linarith
  refine ⟨ha',?_⟩
  rw [← one_pow 2, sq_sub_sq,abs_mul]
  have h₃ : |ratioAt y p * w.undo p + 1| ≤ 3 :=
    (abs_add_le _ _).trans (by rw [abs_one]; linarith)
  exact (mul_le_mul h₃ hd' (abs_nonneg _) (by norm_num)).trans_eq (by ring)

end Reference
end Critical.Shield.Reset
end
