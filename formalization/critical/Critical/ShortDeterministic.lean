import Critical.ShortQuarter
import Critical.ShortScale

/-!
# Deterministic bound for the smoothed effective potential

A quarter heat applied to the inverse short Green multiplier gives a
bounded operator. This removes a short Green factor from each side of
the exact difference of resolvents, without applying an unbounded
inverse to the effective potential.
-/
noncomputable section
namespace Critical.ShortTest
open FixedMass PAM4D MeasureTheory Modes Readout
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 120000

namespace HeatVectors

private def damped (w : ℝ) (z : Record.Box) (k : Grid 4) :=
  w^2 * ((a z).ω k + correctionSymbol (w^2) ((a z).ω k)) * (price w z k)⁻¹

private theorem damped_bound {w : ℝ} (hw : 0 < w) (z : Record.Box) (k : Grid 4) :
    ‖(damped w z k : ℂ)‖ ≤ 5 := by
  have ht := sq_pos_of_pos hw
  have hx := (a z).pos k
  have hc := correctionSymbol_pos ht hx
  have hp : 0 < price w z k := Real.exp_pos _
  have hb := mul_le_mul_of_nonneg_left (correctionSymbol_le_inv_time ht hx) ht.le
  rw [mul_inv_cancel₀ ht.ne'] at hb
  rw [damped,Complex.norm_real,Real.norm_of_nonneg (by positivity),
    ← div_eq_mul_inv,div_le_iff₀ hp,price]
  linarith only [hb,Real.add_one_le_exp (w^2*(a z).ω k/4),mul_nonneg ht.le hx.le]

variable {w : ℝ} (hw : 0 < w) (z : Record.Box)

def quarterGenerator : UnitTorusOperator :=
  torusFourierMultiplier (fun k => (damped w z k:ℂ)) (by norm_num : (0:ℝ) ≤ 5)
    (damped_bound hw z)

theorem quarterGenerator_norm : ‖quarterGenerator hw z‖ ≤ 5 :=
  torusFourierMultiplier_norm_le _ _ _

include hw in
private theorem cancel (k : Grid 4) :
    damped w z k * ((w^2)⁻¹ * cutoffGreenSymbol (w^2) (matrixSymbol z.matrix k)) =
      (price w z k)⁻¹ := by
  let x := (a z).ω k
  have hx : 0 < x := (a z).pos k
  have ht := sq_pos_of_pos hw
  change w^2*(x+correctionSymbol (w^2) x)*(price w z k)⁻¹ *
    ((w^2)⁻¹ * cutoffGreenSymbol (w^2) x) = _
  calc
    _ = (price w z k)⁻¹ * (w^2*(w^2)⁻¹) *
        (cutoffGreenSymbol (w^2) x * (x+correctionSymbol (w^2) x)) := by ring
    _ = _ := by rw [mul_inv_cancel₀ ht.ne',cutoffGreenSymbol_mul_regularized ht hx,mul_one,mul_one]

theorem quarterGenerator_K :
    quarterGenerator hw z * K w z = quarter w z ∧
    K w z * quarterGenerator hw z = quarter w z := by
  constructor <;> apply ContinuousLinearMap.ext <;> intro u <;>
    apply (torusOperatorFourierBasis 1).repr.injective <;> ext k
  · rw [ContinuousLinearMap.mul_apply,quarterGenerator,torusFourierMultiplier_repr,
      K_repr hw,quarter,torusFourierMultiplier_repr,← mul_assoc,← Complex.ofReal_mul,cancel hw]
  · rw [ContinuousLinearMap.mul_apply,K_repr hw,quarterGenerator,torusFourierMultiplier_repr,
      quarter,torusFourierMultiplier_repr,mul_left_comm,← mul_assoc,← Complex.ofReal_mul,cancel hw]

end HeatVectors

namespace ShortAt
open HeatVectors

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {N D ξ a w : ℝ} {b : Record.Band φ W N D ξ a}

theorem sandwich_size (y : ShortAt b w) (hw : 0 < w) (h₁ : w ≤ 1) (z : Record.Box)
    (ha : reference b.p = HeatVectors.a z) (ω : Ω × ℝ) :
    ‖quarter w z * (y.random hw h₁ z).V ω * quarter w z‖ ≤ 25*(1/(10*b.layers.δ)+1) := by
  let d := y.random hw h₁ z
  let A := quarterGenerator hw z
  have hA : ‖A‖ ≤ 5 := quarterGenerator_norm hw z
  have hl : A * d.K = quarter w z := (quarterGenerator_K hw z).1
  have hr : d.K * A = quarter w z := (quarterGenerator_K hw z).2
  have he : quarter w z * d.V ω * quarter w z = A * (d.W ω - d.K) * A := by
    have hs : d.W ω - d.K = d.K * d.V ω * d.K := y.effective hw h₁ z ha ω
    rw [hs,show A * (d.K * d.V ω * d.K) * A = (A * d.K) * d.V ω * (d.K * A)
      by simp only [mul_assoc],hl,hr]
  have hb : ‖d.W ω - d.K‖ ≤ 1/(10*b.layers.δ)+1 :=
    (norm_sub_le _ _).trans (add_le_add (y.W_size hw h₁ z ω) (green_norm hw z))
  change ‖quarter w z * d.V ω * quarter w z‖ ≤ _
  rw [he]
  refine (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right
    (norm_mul_le _ _) (norm_nonneg _)).trans ?_)
  exact (mul_le_mul (mul_le_mul hA hb (norm_nonneg _) (by norm_num)) hA
    (norm_nonneg _) (mul_nonneg (by norm_num) ((norm_nonneg _).trans hb))).trans_eq (by ring)

end ShortAt

end Critical.ShortTest
