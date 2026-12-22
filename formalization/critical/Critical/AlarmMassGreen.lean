import Critical.AlarmMassDiff
import Critical.Effective
import Critical.GapSymbol

/-! The free kernel at a fixed anisotropic symbol. Its logarithmic
derivative is the heat connector on the two-sided Fourier domain. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory PAM4D Set FixedMass RealAxis RealAxis.HeatSymbol
open scoped FixedMass Topology InnerProductSpace

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

variable (a : HeatSymbol)

def green (t : ℝ) := a.shortGreen (-Real.log (Real.sqrt t))
def heat (t : ℝ) := a.halfHeat (-Real.log (Real.sqrt t)) ^ 2

theorem green_repr {t : ℝ} (ht : 0 < t) (u : UnitTorusL2) (k : Grid 4) :
    (torusOperatorFourierBasis 1).repr (green a t u) k =
      (cutoffGreenSymbol t (a.ω k) : ℂ) * (torusOperatorFourierBasis 1).repr u k := by
  rw [green,shortGreen,torusFourierMultiplier_repr]
  simp only [time,neg_neg,Real.exp_log (Real.sqrt_pos.mpr ht),Real.sq_sqrt ht.le]

theorem heat_repr {t : ℝ} (ht : 0 < t) (u : UnitTorusL2) (k : Grid 4) :
    (torusOperatorFourierBasis 1).repr (heat a t u) k =
      (freeHeatSymbol t (a.ω k) : ℂ) * (torusOperatorFourierBasis 1).repr u k := by
  rw [heat,sq,ContinuousLinearMap.mul_apply,halfHeat,torusFourierMultiplier_repr,
    torusFourierMultiplier_repr,← mul_assoc,← Complex.ofReal_mul]
  simp only [time,neg_neg,Real.exp_log (Real.sqrt_pos.mpr ht),Real.sq_sqrt ht.le]
  unfold freeHeatSymbol
  rw [← Real.exp_add]
  congr 3
  ring

theorem norm_heat (t : ℝ) : ‖heat a t‖ ≤ 1 := by
  unfold heat
  have hh : ‖a.halfHeat (-Real.log (Real.sqrt t))‖ ≤ 1 :=
    torusFourierMultiplier_norm_le _ _ _
  rw [sq]
  exact (norm_mul_le _ _).trans ((mul_le_mul hh hh (norm_nonneg _) zero_le_one).trans_eq (one_mul _))

def radiusTime (x : ℝ) := Real.exp x ^ 2
theorem pos (x : ℝ) : 0 < radiusTime x := sq_pos_of_pos (Real.exp_pos _)

theorem radius_deriv (x : ℝ) : HasDerivAt radiusTime (2 * radiusTime x) x := by
  convert (Real.hasDerivAt_exp x).pow 2 using 1
  unfold radiusTime
  norm_num
  ring

def connector (x : ℝ) := (2 * radiusTime x) • heat a (radiusTime x)

theorem continuous_connector : Continuous (connector a) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have h := (radius_deriv x).continuousAt
  have ht := heat_cont a.pos (heat_repr a) (pos x)
  exact (continuousAt_const.mul h).smul (ht.comp h)

theorem norm_connector {x t : ℝ} (ht : radiusTime x ≤ t) :
    ‖connector a x‖ ≤ 2*t := by
  have hc : 0 < 2 * radiusTime x := mul_pos zero_lt_two (pos _)
  unfold connector
  refine (norm_smul_le (2*radiusTime x) (heat a (radiusTime x))).trans ?_
  rw [Real.norm_of_nonneg hc.le]
  exact (mul_le_of_le_one_right hc.le (norm_heat a _)).trans (by linarith only [ht])

theorem deriv_green (x : ℝ) :
    HasDerivAt (fun t => green a (radiusTime t)) (connector a x) x :=
  (green_deriv a.pos (green_repr a) (heat_repr a) (pos x)).scomp x (radius_deriv x)

theorem inverse {R : UnitTorusOperator} (hd : IsDomainInverse a.D R)
    {t : ℝ} : IsDomainInverse
      (a.D + (Screen.corr a t).toLinearMap.comp UnitTorusDomain.subtype) (green a t) := by
  let s := -Real.log (Real.sqrt t)
  have he (v : UnitTorusDomain) : a.shortGreen s (a.screened s a.D v) = v := by
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    rw [shortGreen,torusFourierMultiplier_repr,regularized_repr,← mul_assoc,
      ← Complex.ofReal_mul,cutoffGreenSymbol_mul_regularized (time_pos s) (a.pos k),
      Complex.ofReal_one,one_mul]
  have hm (u : UnitTorusL2) : a.shortGreen s u ∈ UnitTorusDomain := by
    let x := a.L s (a.shortGreen s u)
    let v := R (u-x)
    have hv : v ∈ UnitTorusDomain := hd.inDomain _
    have hu : a.D ⟨v,hv⟩ = u-x := hd.apply_inverse _
    suffices a.shortGreen s u = v from this.symm ▸ hv
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    have hh := D_repr a ⟨v,hv⟩ k
    rw [hu,map_sub,lp.coeFn_sub,Pi.sub_apply] at hh
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (a.pos k).ne')
    refine Eq.trans ?_ hh
    unfold x
    rw [L,torusFourierMultiplier_repr,eq_sub_iff_add_eq,← add_mul,
      shortGreen,torusFourierMultiplier_repr,← mul_assoc,← Complex.ofReal_add,
      ← Complex.ofReal_mul,mul_comm _ (cutoffGreenSymbol _ _),
      cutoffGreenSymbol_mul_regularized (time_pos s) (a.pos k),Complex.ofReal_one,one_mul]
  change IsDomainInverse (a.screened s a.D) (a.shortGreen s)
  refine ⟨hm,?_,he⟩
  intro u
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [regularized_repr]
  change _ * (torusOperatorFourierBasis 1).repr (a.shortGreen s u) k = _
  rw [shortGreen,torusFourierMultiplier_repr,← mul_assoc,← Complex.ofReal_mul,
    mul_comm _ (cutoffGreenSymbol _ _),cutoffGreenSymbol_mul_regularized (time_pos s) (a.pos k),
    Complex.ofReal_one,one_mul]

end Critical.Shield.Alarm.Mass
