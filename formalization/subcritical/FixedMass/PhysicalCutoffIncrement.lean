import FixedMass.EffectiveFlow
import FixedMass.TerminalMultipliers

/-! The free cutoff increment between two scales, with one heat smoothing
factor assigned to each endpoint. -/

open MeasureTheory PAM4D
open scoped Interval

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def cutoffResidualIncrement (m a b α : ℝ) (hm : 0 < m) : UnitTorusOperator :=
  let d := α * (a + b)
  (Real.exp (-m * d) : ℂ) • (cutoffGreenPath m hm (b - d) - cutoffGreenPath m hm (a - d))

def cutoffResidualSymbol (m a b α : ℝ) (k : Grid 4) : ℝ :=
  let d := α * (a + b)
  let x := massiveFrequency m k
  Real.exp (-m*d) * (cutoffGreenSymbol (b-d) x - cutoffGreenSymbol (a-d) x)

theorem cutoffResidualIncrement_repr {m a b α : ℝ} (hm : 0 < m)
    (hab : a ≤ b) (hShift : α*(a+b) < a) (f : UnitTorusL2) (k : Grid 4) :
    (torusOperatorFourierBasis 1).repr (cutoffResidualIncrement m a b α hm f) k =
      (cutoffResidualSymbol m a b α k : ℂ) * (torusOperatorFourierBasis 1).repr f k := by
  let d := α*(a+b)
  change (torusOperatorFourierBasis 1).repr
    (((Real.exp (-m*d) : ℂ) • (cutoffGreenPath m hm (b-d) - cutoffGreenPath m hm (a-d))) f) k = _
  have ha : 0 < a-d := sub_pos.mpr hShift
  have hb : 0 < b-d := ha.trans_le (sub_le_sub_right hab _)
  rw [cutoffGreenPath_of_pos hm ha, cutoffGreenPath_of_pos hm hb]
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,map_smul,map_sub,
    lp.coeFn_smul,lp.coeFn_sub,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,cutoffGreen_repr,
    cutoffResidualSymbol,Complex.ofReal_mul,Complex.ofReal_sub,d]
  ring

theorem cutoffResidualIncrement_eq_integral {m a b α : ℝ} (hm : 0 < m)
    (hab : a ≤ b) (hα : α * (a + b) < a) :
    cutoffResidualIncrement m a b α hm =
      (Real.exp (-m * (α * (a + b))) : ℂ) •
        ∫ t in (a - α * (a + b))..(b - α * (a + b)), massiveHeatPath m t := by
  unfold cutoffResidualIncrement
  dsimp only
  rw [cutoffGreenPath_sub_eq_integral hm (sub_pos.mpr hα) (sub_le_sub_right hab _)]

theorem massiveHeat_eq_mass_mul_torusFourierHeat {m t : ℝ} (ht : 0 < t) :
    massiveHeat m t ht = (Real.exp (-m*t) : ℂ) • torusFourierHeat (L := 1) t ht.le := by
  ext f : 1
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  simp only [ContinuousLinearMap.smul_apply, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    massiveHeat_repr, torusFourierHeat_repr, torusHeatSymbol, freeHeatSymbol, massiveFrequency,
    Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_mul]
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  ring

theorem massiveHeat_norm_le_one {m t : ℝ} (hm : 0 ≤ m) (ht : 0 < t) : ‖massiveHeat m t ht‖ ≤ 1 := by
  rw [massiveHeat_eq_mass_mul_torusFourierHeat ht]
  refine (norm_smul_le (Real.exp (-m*t) : ℂ) (torusFourierHeat (L := 1) t ht.le)).trans ?_
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
  have hExp : Real.exp (-m*t) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hm) ht.le)
  simpa only [one_mul] using mul_le_mul hExp (torusFourierHeat_norm_le (L := 1) t ht.le)
    (norm_nonneg _) zero_le_one

theorem cutoffResidualIncrement_norm_le {m a b α : ℝ} (hm : 0 < m)
    (ha : 0 < a) (hab : a ≤ b) (hα : 0 ≤ α) (hShift : α*(a+b) < a) :
    ‖cutoffResidualIncrement m a b α hm‖ ≤ b-a := by
  rw [cutoffResidualIncrement_eq_integral hm hab hShift]
  let d := α*(a+b)
  let H : UnitTorusOperator := ∫ t in (a-d)..(b-d), massiveHeatPath m t
  refine (norm_smul_le (Real.exp (-m*d) : ℂ) H).trans ?_
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
  have hd : 0 ≤ d := mul_nonneg hα (add_nonneg ha.le (ha.le.trans hab))
  have hInt : ‖H‖ ≤ b-a := by
    unfold H
    have hEnds : a-d ≤ b-d := sub_le_sub_right hab _
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) (fun t ht ↦ ?_)).trans_eq ?_
    · have hT : 0 < t := (sub_pos.mpr hShift).trans (Set.uIoc_of_le hEnds ▸ ht).1
      rw [massiveHeatPath_of_pos hT]
      exact massiveHeat_norm_le_one hm.le hT
    · rw [show b-d-(a-d) = b-a by ring, abs_of_nonneg (sub_nonneg.mpr hab)]
      ring
  refine (mul_le_mul_of_nonneg_left hInt (Real.exp_nonneg _)).trans ?_
  exact mul_le_of_le_one_left (sub_nonneg.mpr hab) (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hm.le) hd))

private theorem cutoffGreenSymbol_shift {x a b d : ℝ} :
    cutoffGreenSymbol b x - cutoffGreenSymbol a x =
      Real.exp (-(d * x)) * (cutoffGreenSymbol (b - d) x - cutoffGreenSymbol (a - d) x) := by
  simp only [cutoffGreenSymbol, freeHeatSymbol]
  rw [← sub_div, ← sub_div, ← mul_div_assoc]
  congr 1
  rw [sub_sub_sub_cancel_left, sub_sub_sub_cancel_left, mul_sub,
    ← Real.exp_add, ← Real.exp_add]
  congr 1 <;> congr 1 <;> ring

theorem cutoffGreen_sub_factor_residual {m a b α : ℝ} (hm : 0 < m)
    (ha : 0 < a) (hab : a ≤ b) (hα : 0 ≤ α) (hShift : α * (a + b) < a) :
    cutoffGreen m b hm (ha.trans_le hab) - cutoffGreen m a hm ha =
      terminalSmoothing α a hα ha * cutoffResidualIncrement m a b α hm *
        terminalSmoothing α b hα (ha.trans_le hab) := by
  let d := α * (a + b)
  have hb := ha.trans_le hab
  have had : 0 < a - d := sub_pos.mpr hShift
  have hbd : 0 < b - d := had.trans_le (sub_le_sub_right hab d)
  unfold cutoffResidualIncrement
  dsimp only
  rw [cutoffGreenPath_of_pos hm hbd, cutoffGreenPath_of_pos hm had,
    terminalSmoothing_eq_torusFourierHeat, terminalSmoothing_eq_torusFourierHeat]
  ext f : 1
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply, ContinuousLinearMap.smul_apply,
    map_sub, map_smul, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    cutoffGreen_repr, torusFourierHeat_repr, torusHeatSymbol]
  let q := squareSum (periodicFrequency 1 k)
  let x := massiveFrequency m k
  let z := (torusOperatorFourierBasis 1).repr f k
  change (cutoffGreenSymbol b x : ℂ) * z - (cutoffGreenSymbol a x : ℂ) * z =
    (Real.exp (-m * d) : ℂ) *
      (Complex.exp (-((α * a * q : ℝ) : ℂ)) *
          ((cutoffGreenSymbol (b - d) x : ℂ) * (Complex.exp (-((α * b * q : ℝ) : ℂ)) * z)) -
        Complex.exp (-((α * a * q : ℝ) : ℂ)) *
          ((cutoffGreenSymbol (a - d) x : ℂ) * (Complex.exp (-((α * b * q : ℝ) : ℂ)) * z)))
  rw [← sub_mul, ← Complex.ofReal_sub, cutoffGreenSymbol_shift (d := d)]
  have hScalar : (Real.exp (-(d * x)) : ℂ) =
      Complex.exp (-((α * a * q : ℝ) : ℂ)) * (Real.exp (-m * d) : ℂ) *
        Complex.exp (-((α * b * q : ℝ) : ℂ)) := by
    rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    dsimp only [d,x,massiveFrequency]
    push_cast
    change -( (α : ℂ) * (a + b) * (m + q)) = _
    ring
  rw [Complex.ofReal_mul, hScalar, Complex.ofReal_sub]
  ring

theorem terminalSmoothing_subtime_mul {a b α : ℝ} (ha : 0 < a) (hab : a ≤ b) (hα : 0 ≤ α) :
    let E := torusFourierHeat (L := 1) (α * (b - a)) (mul_nonneg hα (sub_nonneg.mpr hab))
    let Sₐ := terminalSmoothing α a hα ha
    let Sᵦ := terminalSmoothing α b hα (ha.trans_le hab)
    E * Sₐ = Sᵦ ∧ Sₐ * E = Sᵦ := by
  intro E Sₐ Sᵦ
  dsimp only [E, Sₐ, Sᵦ]
  rw [terminalSmoothing_eq_torusFourierHeat, terminalSmoothing_eq_torusFourierHeat]
  constructor <;> ext f : 1 <;>
    apply (torusOperatorFourierBasis 1).repr.injective <;> ext k <;>
    simp only [ContinuousLinearMap.mul_apply, torusFourierHeat_repr, torusHeatSymbol, ← mul_assoc,
      ← Complex.exp_add] <;> congr 2 <;> push_cast <;> ring

/-- Exact change of the actual smoothed effective potential while the
screening multiplier is fixed. The first factor in the correction uses
only the effective potential at the starting cutoff. -/
theorem smoothedEffectivePotential_sub_of_cutoff_change {m a b α : ℝ} (hm : 0 < m)
    (ha : 0 < a) (hab : a ≤ b) (hα : 0 ≤ α) (hShift : α * (a + b) < a)
    (U : UnitTorusOperator)
    (hA : IsUnit (1 - U * cutoffGreen m a hm ha))
    (hB : IsUnit (1 - U * cutoffGreen m b hm (ha.trans_le hab))) :
    let E := torusFourierHeat (L := 1) (α * (b - a)) (mul_nonneg hα (sub_nonneg.mpr hab))
    let A := terminalSmoothing α a hα ha * effectivePotential (cutoffGreen m a hm ha) U *
      terminalSmoothing α a hα ha
    let B := terminalSmoothing α b hα (ha.trans_le hab) *
      effectivePotential (cutoffGreen m b hm (ha.trans_le hab)) U * terminalSmoothing α b hα (ha.trans_le hab)
    B - E * A * E = E * A * cutoffResidualIncrement m a b α hm * B := by
  intro E A B
  obtain ⟨hLeft, hRight⟩ := terminalSmoothing_subtime_mul ha hab hα
  let S := terminalSmoothing α a hα ha
  let T := terminalSmoothing α b hα (ha.trans_le hab)
  let V := effectivePotential (cutoffGreen m a hm ha) U
  let W := effectivePotential (cutoffGreen m b hm (ha.trans_le hab)) U
  let H := cutoffResidualIncrement m a b α hm
  have hVL : W - V = V * (S * H * T) * W := by
    rw [← cutoffGreen_sub_factor_residual hm ha hab hα hShift]
    exact effectivePotential_sub_of_cutoff_change hA hB
  change E * S = T at hLeft
  change S * E = T at hRight
  have hTransport : E * (S * V * S) * E = T * V * T := by
    calc
      _ = (E * S) * V * (S * E) := by noncomm_ring
      _ = _ := by rw [hLeft, hRight]
  change T * W * T - E * (S * V * S) * E = E * (S * V * S) * H * (T * W * T)
  calc
    _ = T * (W - V) * T := by rw [hTransport, mul_sub, sub_mul]
    _ = _ := by rw [hVL, ← hLeft]; noncomm_ring

end FixedMass
