import Critical.RadialSymbols
import Critical.TransitFreezeTrigger

noncomputable section
namespace Critical.Shield.Freeze
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open scoped FixedMass InnerProductSpace ContinuousMap
local instance transitFreezeShiftInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

variable {Z : Type} [MeasurableSpace Z] {t w δ D ε : ℝ}


open Screen

private theorem scalar {x y t : ℝ} (hx : 0 < x) (ht : 0 < t) (h : x ≤ y) :
    |correctionSymbol t x - correctionSymbol t y| ≤ 4*((y-x)/x)/t := by
  let r := y/x
  have hr : 1 ≤ r := (one_le_div hx).mpr h
  have hm : 0 < t*r := mul_pos ht (lt_of_lt_of_le zero_lt_one hr)
  have he : correctionSymbol t y = r*correctionSymbol (t*r) x := by
    conv => lhs; rw [show y = r*x from (div_mul_cancel₀ _ hx.ne').symm]
    rw [correctionSymbol,correctionSymbol,← mul_assoc,← mul_div_assoc r x]
  have hs := correctionSymbol_norm_sub_le hx ht (le_mul_of_one_le_right ht.le hr) le_rfl
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr (le_mul_of_one_le_right ht.le hr))] at hs
  rw [abs_of_nonneg (sub_nonneg.mpr (corr_antitone ht hx h)),he]
  rw [← neg_sub]
  refine (neg_le_neg (sub_le_sub (le_mul_of_one_le_left
    (correctionSymbol_pos hm hx).le hr) le_rfl)).trans ((neg_le_abs _).trans ?_)
  exact hs.trans_eq (by unfold r; field_simp; ring)

variable {G H : KineticMatrix}

theorem corr_sharp (hG : matrixCube G (1/8)) (hH : matrixCube H (1/8))
    (ht : 0 < t) (he : 0 ≤ ε) (h : ∀ i j, |G i j - H i j| ≤ ε) :
    ‖Screen.corr (matrixHeat G hG) t - Screen.corr (matrixHeat H hH) t‖ ≤ 32*ε/t := by
  let m (k : Grid 4) : ℂ := ↑(correctionSymbol t (matrixSymbol G k) -
    correctionSymbol t (matrixSymbol H k))
  have hc : 0 ≤ 32*ε/t := by positivity
  have hm (k) : ‖m k‖ ≤ 32*ε/t := by
    unfold m
    rw [Complex.norm_real,Real.norm_eq_abs]
    have hdiff := abs_le.mp (matrixSymbol_change he h k)
    rcases le_total (matrixSymbol G k) (matrixSymbol H k) with hle|hle
    · have hp : 0 < matrixSymbol G k := (matrixHeat G hG).pos k
      have hh : 1 + frequency k ≤ 2*matrixSymbol G k := (matrixHeat G hG).lower k
      refine (scalar hp ht hle).trans (div_le_div_of_nonneg_right ?_ ht.le)
      rw [← mul_div_assoc,div_le_iff₀ hp]
      linarith only [hdiff.1,mul_le_mul_of_nonneg_left hh he,he]
    rw [abs_sub_comm]
    have hp : 0 < matrixSymbol H k := (matrixHeat H hH).pos k
    have hh : 1 + frequency k ≤ 2*matrixSymbol H k := (matrixHeat H hH).lower k
    refine (scalar hp ht hle).trans (div_le_div_of_nonneg_right ?_ ht.le)
    rw [← mul_div_assoc,div_le_iff₀ hp]
    linarith only [hdiff.2,mul_le_mul_of_nonneg_left hh he,he]
  have h₀ : Screen.corr (matrixHeat G hG) t - Screen.corr (matrixHeat H hH) t =
      torusFourierMultiplier m hc hm := by
    ext u : 1
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    simp only [ContinuousLinearMap.sub_apply,map_sub,lp.coeFn_sub,Pi.sub_apply,
      torusFourierMultiplier_repr,corr_repr _ ht,m,matrixHeat,Complex.ofReal_sub,sub_mul]
  rw [h₀]
  exact torusFourierMultiplier_norm_le _ _ _

theorem corr (hG : matrixCube G (1/8)) (hH : matrixCube H (1/8))
    (ht : 0 < t) (he : 0 ≤ ε) (_hu : ε ≤ 1/16) (h : ∀ i j, |G i j - H i j| ≤ ε) :
    ‖Screen.corr (matrixHeat G hG) t - Screen.corr (matrixHeat H hH) t‖ ≤ 128*ε/t := by
  exact (corr_sharp hG hH ht he h).trans (div_le_div_of_nonneg_right
    (by linarith only [he]) ht.le)

theorem rayleigh (a b : RealAxis.HeatSymbol) (ht : 0 < t) (l : Sample Z)
    (z : Z) (R : ℝ) (x : UnitTorus) :
    |Screen.rayleigh a (Screen.form (l.A z)) t (testing R x) -
      Screen.rayleigh b (Screen.form (l.A z)) t (testing R x)| ≤
        t * ‖Screen.corr a t - Screen.corr b t‖ := by
  let U := Screen.corr a t - Screen.corr b t
  let d : Sample Z := {
    ref := l.ref
    V := fun y => l.V y + U
    meas := fun f => (l.meas f).add_const _
    symm := fun y f g => by
      rw [ContinuousLinearMap.add_apply,ContinuousLinearMap.add_apply,inner_add_left,inner_add_right,
        l.symm]
      unfold U Screen.corr
      rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.sub_apply,inner_sub_left,inner_sub_right,
        a.sym_L,b.sym_L] }
  have he (f) : level a (Screen.form (l.A z)) t f = level b (Screen.form (d.A z)) t f := by
    rw [level,level,Screen.form,Screen.form,Sample.apply,Sample.apply]
    simp only [d,U,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,inner_add_left,
      inner_sub_left,Complex.add_re,Complex.sub_re]
    ring
  have hh := VaryMass.rayleigh_two (b := d) (c := l) b ht rfl R z x
  rw [show d.V z - l.V z = U from add_sub_cancel_left _ _] at hh
  simp_rw [Screen.rayleigh,he]
  exact hh

end Critical.Shield.Freeze
