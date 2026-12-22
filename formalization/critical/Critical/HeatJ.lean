import Critical.HeatVectors
import Mathlib.Analysis.SpecialFunctions.Integrals

/-!
# The heat integral in the quadratic term of Section 13

The longer short Green operator is still measured in units of w.
The first summand accounts for times from 1 to 2, the second for
times from 2 to 2 + M².
-/
noncomputable section
namespace Critical.ShortTest.HeatVectors
open PAM4D FixedMass Modes RealAxis RealAxis.HeatSymbol MeasureTheory
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 120000

def K' (w M : ℝ) (z : Record.Box) : UnitTorusOperator :=
  (((w^2)⁻¹:ℝ):ℂ) • (a z).shortGreen (-Real.log (M*w))

def J (w M : ℝ) (z : Record.Box) : UnitTorusOperator :=
  K w z * P w z + P w z * K' w M z * P w z

private theorem scalar_integral {w x : ℝ} (hw : 0 < w) (hx : 0 < x) (M : ℝ) :
    ((w^2)⁻¹ * cutoffGreenSymbol (w^2) x) * freeHeatSymbol (w^2) x +
    freeHeatSymbol (w^2) x * ((w^2)⁻¹ * cutoffGreenSymbol ((M*w)^2) x) *
      freeHeatSymbol (w^2) x =
      ∫ t in (1:ℝ)..(2+M^2), Real.exp (-(t*(w^2*x))) := by
  have hp := mul_pos (sq_pos_of_pos hw) hx
  rw [show (fun t : ℝ => Real.exp (-(t*(w^2*x)))) =
        (fun t => Real.exp (t * -(w^2*x))) by funext t; rw [mul_neg],
    intervalIntegral.integral_comp_mul_right Real.exp (neg_ne_zero.mpr hp.ne'),
    integral_exp,smul_eq_mul,one_mul,
    show (2+M^2)*(-(w^2*x)) = -(w^2)*x + (-(M*w)^2*x + -(w^2)*x) by ring,
    Real.exp_add,Real.exp_add]
  unfold cutoffGreenSymbol freeHeatSymbol
  simp only [neg_mul]
  field_simp
  ring

variable {w M : ℝ} (hw : 0 < w) (hM : 0 < M) (z : Record.Box)

include hw hM
theorem K'_repr (u : UnitTorusL2) (k : Grid 4) :
    (torusOperatorFourierBasis 1).repr (K' w M z u) k =
      (((w^2)⁻¹ * cutoffGreenSymbol ((M*w)^2) ((a z).ω k) : ℝ):ℂ) *
        (torusOperatorFourierBasis 1).repr u k := by
  rw [K',ContinuousLinearMap.smul_apply,map_smul,lp.coeFn_smul,Pi.smul_apply,
    smul_eq_mul,shortGreen,torusFourierMultiplier_repr,Complex.ofReal_mul,mul_assoc,
    time_eq (mul_pos hM hw)]

theorem J_repr (u : UnitTorusL2) (k : Grid 4) :
    (torusOperatorFourierBasis 1).repr (J w M z u) k =
      (((∫ t in (1:ℝ)..(2+M^2), Real.exp (-(t*(w^2*(a z).ω k)))) : ℝ) : ℂ) *
        (torusOperatorFourierBasis 1).repr u k := by
  rw [J,ContinuousLinearMap.add_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    map_add,lp.coeFn_add,Pi.add_apply,K_repr hw,P_repr hw,P_repr hw,
    K'_repr hw hM,P_repr hw,← scalar_integral hw ((a z).pos k)]
  simp only [a,matrixHeat,Complex.ofReal_add,Complex.ofReal_mul,add_mul,mul_assoc]

theorem J_coeff_pos (k : Grid 4) :
    0 < ∫ t in (1:ℝ)..(2+M^2), Real.exp (-(t*(w^2*(a z).ω k))) := by
  rw [← scalar_integral hw ((a z).pos k)]
  have hk := cutoffGreenSymbol_pos (sq_pos_of_pos hw) ((a z).pos k)
  have hq := cutoffGreenSymbol_pos (sq_pos_of_pos (mul_pos hM hw)) ((a z).pos k)
  have ht := freeHeatSymbol_pos (w^2) ((a z).ω k)
  positivity

omit hw hM in
theorem J_coeff_le (w M : ℝ) (z : Record.Box) (k : Grid 4) :
    (∫ t in (1:ℝ)..(2+M^2), Real.exp (-(t*(w^2*(a z).ω k)))) ≤ 1 + M^2 := by
  have he : 1 ≤ 2 + M^2 := by linarith only [sq_nonneg M]
  have hc : Continuous (fun t : ℝ => Real.exp (-(t*(w^2*(a z).ω k)))) := by fun_prop
  calc
    _ ≤ ∫ _ in (1:ℝ)..(2+M^2), (1:ℝ) := by
      apply intervalIntegral.integral_mono_on he (hc.intervalIntegrable _ _) intervalIntegrable_const
      intro t ht
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr
        (mul_nonneg (zero_le_one.trans ht.1) (mul_nonneg (sq_nonneg _) ((a z).pos k).le)))
    _ = _ := by rw [intervalIntegral.integral_const,smul_eq_mul]; ring

theorem J_adjoint : (J w M z).adjoint = J w M z := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_right ℂ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_left]
  let e := (torusOperatorFourierBasis 1).repr
  rw [← e.inner_map_map u,← e.inner_map_map (J w M z u),lp.inner_eq_tsum,lp.inner_eq_tsum]
  refine tsum_congr fun k => ?_
  change ⟪e u k,e (J w M z v) k⟫_ℂ = ⟪e (J w M z u) k,e v k⟫_ℂ
  simp only [e,J_repr hw hM,← smul_eq_mul,inner_smul_right,inner_smul_left,Complex.conj_ofReal]

theorem J_positive : (J w M z).IsPositive := by
  refine ⟨J_adjoint hw hM z,fun u => ?_⟩
  let e := (torusOperatorFourierBasis 1).repr
  let x := e u
  let y := e (J w M z u)
  change 0 ≤ (⟪J w M z u,u⟫_ℂ).re
  rw [← e.inner_map_map]
  have ht : HasSum (fun k : Grid 4 => ⟪y k,x k⟫_ℂ) ⟪y,x⟫_ℂ := lp.hasSum_inner _ _
  refine hasSum_le (fun k => ?_) hasSum_zero (ht.mapL Complex.reCLM)
  change 0 ≤ (⟪e (J w M z u) k,e u k⟫_ℂ).re
  simp only [e,J_repr hw hM,← smul_eq_mul,inner_smul_left,Complex.conj_ofReal]
  simp only [smul_eq_mul,Complex.re_ofReal_mul]
  exact mul_nonneg (J_coeff_pos hw hM z k).le
    ((sq_nonneg ‖x k‖).trans_eq (norm_sq_eq_re_inner (𝕜 := ℂ) (x k)))

theorem J_norm : ‖J w M z‖ ≤ 1 + M^2 := by
  let b (k : Grid 4) := (((∫ t in (1:ℝ)..(2+M^2), Real.exp (-(t*(w^2*(a z).ω k)))) : ℝ) : ℂ)
  have hb (k) : ‖b k‖ ≤ 1 + M^2 := by
    unfold b
    rw [Complex.norm_real,Real.norm_of_nonneg (J_coeff_pos hw hM z k).le]
    exact J_coeff_le w M z k
  have hc : 0 ≤ 1 + M^2 := by positivity
  have he : J w M z = torusFourierMultiplier b hc hb := by
    apply ContinuousLinearMap.ext
    intro u
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    rw [J_repr hw hM,torusFourierMultiplier_repr]
  rw [he]
  exact torusFourierMultiplier_norm_le _ _ _

end Critical.ShortTest.HeatVectors
