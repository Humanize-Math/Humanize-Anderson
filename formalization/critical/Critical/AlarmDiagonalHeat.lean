import Critical.AlarmDiagonalApprox
import Critical.TensorMatrix
import Critical.GapSymbol
import FixedMass.PhysicalHeatDomainApproximation

/-! Replace the anisotropic kinetic operator by two bounded multipliers
on a short heat vector. The error is controlled in the original L² norm. -/
noncomputable section
namespace Critical.Shield.Alarm.Diag
open FixedMass PAM4D MeasureTheory Modes
open scoped FixedMass InnerProductSpace

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

private theorem damping {t z q : ℝ} (ht : 0 < t) (hu : t ≤ 1) (hq : 0 ≤ q)
    (hz : 0 < z) (hb : z ≤ 1+2*q) :
    z^2 * Real.exp (-(t/2*q)) ≤ 81/t^2 := by
  have he : q * Real.exp (-(t/4*q)) ≤ 4/t := by
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (Real.exp_pos _) ht]
    linarith only [Real.add_one_le_exp (t/4*q)]
  have hw : z * Real.exp (-(t/4*q)) ≤ 9/t := by
    have hh := mul_le_mul_of_nonneg_right hb (Real.exp_pos (-(t/4*q))).le
    have hm := Real.exp_le_one_iff.mpr (show -(t/4*q) ≤ 0 by
      exact neg_nonpos.mpr (by positivity))
    have hj : 1 ≤ 1/t := (one_le_div ht).mpr hu
    rw [show 4/t=4*(1/t) by ring] at he
    rw [show 9/t=9*(1/t) by ring]
    linarith only [hh,hm,hj,he]
  have hs := pow_le_pow_left₀ (mul_nonneg hz.le (Real.exp_pos _).le) hw 2
  rw [mul_pow,← Real.exp_nat_mul,div_pow] at hs
  norm_num at hs
  rw [show -(t/2*q) = -(2 * (t/4*q)) by ring]
  exact hs

def approximate (a : RealAxis.HeatSymbol) (τ : ℝ) (u : UnitTorusL2) :=
  ((2*τ⁻¹:ℝ):ℂ) • u - (2:ℂ) • Screen.corr a τ u

theorem error {G : KineticMatrix} (hG : matrixCube G (1/8))
    {t τ : ℝ} (ht : 0 < t) (hu : t ≤ 1) (hτ : 0 < τ) (x : UnitTorus) :
    ‖(matrixKinetic G hG).D (physicalHeatDomain ht x) -
      approximate (matrixHeat G hG) τ (physicalHeatVector ht x)‖ ≤
      (81*τ/t^2)*‖physicalHeatVector (half_pos ht) x‖ := by
  let c (k : Grid 4) := ((matrixSymbol G k - 2*τ⁻¹ +
    2*correctionSymbol τ (matrixSymbol G k) : ℝ):ℂ) * torusHeatSymbol 1 (t/2) k
  have hc (k : Grid 4) : ‖c k‖ ≤ 81*τ/t^2 := by
    have hx : 0 < matrixSymbol G k := (matrixHeat G hG).pos k
    have hq : 0 ≤ frequency k := Finset.sum_nonneg fun _ _ => sq_nonneg _
    simp only [c,norm_mul,Complex.norm_real,Real.norm_eq_abs,torusHeatSymbol,
      Complex.norm_exp,Complex.neg_re,Complex.ofReal_re]
    refine (mul_le_mul_of_nonneg_right (symbol_error hx hτ)
      (Real.exp_pos _).le).trans ?_
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (damping ht hu hq hx ((matrixHeat G hG).upper k)) hτ.le
      ).trans_eq (by ring)
  let T : UnitTorusOperator := torusFourierMultiplier c (by positivity) hc
  have he : (matrixKinetic G hG).D (physicalHeatDomain ht x) -
      approximate (matrixHeat G hG) τ (physicalHeatVector ht x) =
        T (physicalHeatVector (half_pos ht) x) := by
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    simp only [approximate,T,map_sub,lp.coeFn_sub,Pi.sub_apply,map_smul,lp.coeFn_smul,
      Pi.smul_apply,smul_eq_mul,matrixKinetic_repr,Screen.corr_repr _ hτ,
      torusFourierMultiplier_repr]
    have hh : torusFourierHeat (t/2) (half_pos ht).le (physicalHeatVector (half_pos ht) x) =
        physicalHeatVector ht x := by
      convert physicalHeatVector_add (half_pos ht) (half_pos ht) x using 1
      ring
    simp only [physicalHeatDomain,← hh,torusFourierHeat_repr,c,matrixHeat,Complex.ofReal_add,
      Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_ofNat]
    ring
  rw [he]
  exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_right
    (torusFourierMultiplier_norm_le _ _ _) (norm_nonneg _))

end Critical.Shield.Alarm.Diag
