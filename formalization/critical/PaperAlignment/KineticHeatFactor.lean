import PaperAlignment.KineticMaskStrong

/-! Transfer the heat multiplier in the moving domain. -/
noncomputable section
namespace Critical.Modes.Anisotropic
open Filter Function MeasureTheory PAM4D FixedMass Set Shield Shield.Alarm
open Form (H)
open scoped BigOperators ComplexConjugate ContDiff ENNReal InnerProductSpace Topology FixedMass Matrix
local instance remainingHeatUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
set_option maxRecDepth 3100


namespace Transfer
variable {G : KineticMatrix} {α s : ℝ}

def remaining (α : ℝ) (G : KineticMatrix) : KineticMatrix :=
  (1-α)⁻¹ • (G - α • (1 : KineticMatrix))

theorem remaining_value (α : ℝ) (G : KineticMatrix) (i j : Fin 4) :
    remaining α G i j = (1-α)⁻¹ * (G i j - α*(1 : KineticMatrix) i j) := rfl

theorem remaining_bound (hg : matrixCube G (1/128)) (ha : α ≤ 1/4) :
    matrixCube (remaining α G) (1/8) := by
  intro i j
  have hp : 0 < 1-α := by linarith
  rw [remaining_value,show (1-α)⁻¹ * (G i j - α*(1 : KineticMatrix) i j) -
    (1 : KineticMatrix) i j = (1-α)⁻¹ * (G i j - (1 : KineticMatrix) i j) by
      field_simp; ring,abs_mul,abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp]
  exact (hg i j).trans (by linarith only [ha])

theorem remaining_continuous (α : ℝ) : Continuous (remaining α) := by
  unfold remaining
  fun_prop

theorem remaining_symmetric (hs : ∀ i j, G i j = G j i) (α : ℝ) :
    ∀ i j, remaining α G i j = remaining α G j i := by
  intro i j
  rw [remaining_value,remaining_value,hs i j]
  simp [Matrix.one_apply,eq_comm (a := j) (b := i)]

theorem remaining_form (ha : α ≤ 1/4) (x : X) :
    (1-α) * matrixForm (remaining α G) x = matrixForm G x - α * matrixForm 1 x := by
  have hp : 0 < 1-α := by linarith
  simp only [matrixForm,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [remaining_value]
  field_simp
  ring

theorem remaining_symbol (ha : α ≤ 1/4) (k : Grid 4) :
    (1-α) * matrixSymbol (remaining α G) k = matrixSymbol G k - α * frequency k - α := by
  rw [matrixSymbol,mul_add,remaining_form ha,matrixForm_one,matrixSymbol]
  change (1-α)*1+(matrixForm G (periodicFrequency 1 k)-α*frequency k) = _
  ring

theorem remaining_factor (hg : matrixCube G (1/8)) (hu : matrixCube G (1/128))
    (hs : 0 < s) (ha : α ≤ 1/4) (u : UnitTorusL2) :
    Compensate.op hg hs ha u = Real.exp (-(α*s)) •
      Shield.Alarm.Mass.heat (matrixHeat (remaining α G) (remaining_bound hu ha)) ((1-α)*s) u := by
  have hp : 0 < (1-α)*s := mul_pos (by linarith) hs
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  change _ = (torusOperatorFourierBasis 1).repr ((Real.exp (-(α*s)):ℂ) • _) k
  rw [Compensate.op,torusFourierMultiplier_repr,map_smul,lp.coeFn_smul,Pi.smul_apply,
    Shield.Alarm.Mass.heat_repr _ hp,smul_eq_mul,← mul_assoc,← Complex.ofReal_mul]
  change ((Real.exp (-Compensate.exponent G s α k)):ℂ) * _ =
    ((Real.exp (-(α*s)) * Real.exp (-((1-α)*s)*matrixSymbol (remaining α G) k):ℝ):ℂ) * _
  rw [← Real.exp_add, Compensate.exponent]
  have hh := remaining_symbol (G := G) ha k
  congr 3
  linear_combination s * hh

end Transfer
end Critical.Modes.Anisotropic
