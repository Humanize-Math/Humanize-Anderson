import Critical.AnnulusFrozenOrder
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

noncomputable section
namespace Critical.Shield.Frozen
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set RealAxis
open scoped FixedMass InnerProductSpace ContinuousMap
local instance annulusFrozenCostInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 270000

variable {Z : Type} [MeasurableSpace Z] {t w δ D ε : ℝ} {a b : HeatSymbol}

/-- The factor 1 here leaves room for both extremal kinetic matrices. -/
theorem derivative {x : ℝ} (hx : 0 < x) (ht : 0 < t) :
    ‖-freeHeatSymbol t x / (cutoffGreenSymbol t x)^2‖ ≤ 1 / t^2 := by
  have hp := Real.self_le_sinh_iff.mpr (show 0 ≤ t*x/2 by positivity)
  have he : t*x*Real.exp (-(t*x/2)) ≤ 1 - freeHeatSymbol t x := by
    rw [Real.sinh_eq] at hp
    have hh := mul_le_mul_of_nonneg_right hp (Real.exp_pos (-(t*x/2))).le
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,sub_mul,←Real.exp_add,add_neg_cancel,Real.exp_zero,←Real.exp_add,
      show -(t*x/2) + -(t*x/2) = -t*x by ring] at hh
    unfold freeHeatSymbol
    linarith only [hh]
  have hs : t*Real.exp (-(t*x/2)) ≤ cutoffGreenSymbol t x := by
    rw [cutoffGreenSymbol,le_div_iff₀ hx,mul_right_comm]
    exact he
  have hh := pow_le_pow_left₀ (by positivity) hs 2
  rw [mul_pow,sq (Real.exp _),←Real.exp_add,show -(t*x/2) + -(t*x/2) = -t*x by ring] at hh
  rw [norm_div,norm_neg,Real.norm_of_nonneg (freeHeatSymbol_pos _ _).le,
    Real.norm_of_nonneg (sq_nonneg _),div_le_div_iff₀
      (sq_pos_of_pos (cutoffGreenSymbol_pos ht hx)) (sq_pos_of_pos ht),one_mul,mul_comm]
  exact hh

private theorem oscillation {x s : ℝ} (hx : 0 < x) (hs : 0 < s) (hst : s ≤ t) :
    ‖correctionSymbol s x - correctionSymbol t x‖ ≤ (1/s^2)*‖s-t‖ := by
  apply Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u => correctionSymbol u x)
    (f' := fun u => -freeHeatSymbol u x / cutoffGreenSymbol u x ^ 2)
    _ _ (convex_Ici s) hst (le_refl s)
  · intro u hu
    exact (hasDerivAt_correctionSymbol hx (hs.trans_le hu)).hasDerivWithinAt
  · intro u hu
    exact (derivative hx (hs.trans_le hu)).trans (div_le_div_of_nonneg_left zero_le_one
      (by positivity) (pow_le_pow_left₀ hs.le hu 2))

theorem scalar (hd : 0 < δ) (hu : δ ≤ 1/8) (ht : 0 < t) (a : HeatSymbol) (k : Grid 4) :
    |correctionSymbol t ((pick hd hu a).ω k) - correctionSymbol t (a.ω k)| ≤ δ/16/t := by
  let c := 1-δ/32
  have hc : 3/4 ≤ c := by unfold c; linarith only [hu]
  have hc' : c ≤ 1 := by unfold c; linarith only [hd]
  have h₀ : 0 < c := lt_of_lt_of_le (by norm_num : (0:ℝ) < 3/4) hc
  have h₁ := mul_le_of_le_one_right ht.le hc'
  obtain ⟨hl,hr⟩ := sector hd hu a k
  rw [abs_of_nonneg (sub_nonneg.mpr (Screen.corr_antitone ht ((pick hd hu a).pos k) hr))]
  refine (sub_le_sub (Screen.corr_rescale ht (a.pos k) h₀ hc' hl) le_rfl).trans ?_
  have h := oscillation (a.pos k) (mul_pos ht h₀) h₁
  rw [Real.norm_eq_abs, Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr h₁)] at h
  refine ((le_abs_self _).trans h).trans ?_
  rw [show -(t*c-t)=t*(δ/32) by unfold c;ring]
  have hsq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3/4) hc 2
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) ht]
  nlinarith only [mul_le_mul_of_nonneg_right hsq (show 0 ≤ t^2*δ by positivity),show 0 ≤ t^2*δ by positivity]

theorem cost (hd : 0 < δ) (hu : δ ≤ 1/8) (ht : 0 < t) (a : HeatSymbol) :
    ‖Screen.corr (pick hd hu a) t - Screen.corr a t‖ ≤ δ/16/t := by
  let f (k : Grid 4) : ℂ :=
    ↑(correctionSymbol t ((pick hd hu a).ω k) - correctionSymbol t (a.ω k))
  have hc : 0 ≤ δ/16/t := by positivity
  have hf (k) : ‖f k‖ ≤ δ/16/t := by
    unfold f
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact scalar hd hu ht a k
  have he : Screen.corr (pick hd hu a) t - Screen.corr a t =
      torusFourierMultiplier f hc hf := by
    ext u : 1
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    simp only [ContinuousLinearMap.sub_apply,map_sub,lp.coeFn_sub,Pi.sub_apply,
      torusFourierMultiplier_repr,Screen.corr_repr _ ht,f,Complex.ofReal_sub,sub_mul]
  rw [he]
  exact torusFourierMultiplier_norm_le _ _ _

end Critical.Shield.Frozen

