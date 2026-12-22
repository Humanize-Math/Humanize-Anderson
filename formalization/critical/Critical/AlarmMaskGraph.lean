import Critical.AlarmMaskTransfer
import Critical.AlarmIntensity

/-! On a fixed smooth input the earlier test response can be replaced
by the inverse divided by its own cutoff time. Uniform graph bounds
extend the replacement to every fixed L² input by density. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Filter Metric
open scoped ENNReal NNReal FixedMass InnerProductSpace Topology
set_option maxHeartbeats 960000


open Modes
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

namespace HalfMask
variable {s α δ : ℝ} {a : RealAxis.HeatSymbol} {d : Kinetic}

private theorem scalar {x : ℝ} (hs : 0 < s) (hx : 0 < x) :
    0 ≤ s⁻¹ - correctionSymbol s x ∧ s⁻¹ - correctionSymbol s x ≤ x := by
  refine ⟨sub_nonneg.mpr (correctionSymbol_le_inv_time hs hx),?_⟩
  have hh : 1 ≤ s * (x+correctionSymbol s x) := by
    rw [← cutoffGreenSymbol_mul_regularized hs hx]
    exact mul_le_mul_of_nonneg_right (cutoffGreenSymbol_le_time hx)
      (add_pos hx (correctionSymbol_pos hs hx)).le
  rw [sub_le_iff_le_add,← one_div,div_le_iff₀ hs,mul_comm]
  exact hh

theorem corr_error (hs : 0 < s) (a : RealAxis.HeatSymbol) (u : UnitTorusDomain) :
    ‖Screen.corr a s u - (s⁻¹:ℝ) • (u:UnitTorusL2)‖ ≤ 2*‖bareDomainOperator 1 u‖ := by
  let c (k : Grid 4) := ((correctionSymbol s (a.ω k) - s⁻¹)/massiveFrequency 1 k:ℝ)
  have hc (k : Grid 4) : ‖(c k:ℂ)‖ ≤ 2 := by
    have hu := massiveFrequency_pos zero_lt_one k
    obtain ⟨h,h'⟩ := scalar hs (a.pos k)
    unfold c
    rw [Complex.norm_real,Real.norm_eq_abs,abs_div,abs_sub_comm,abs_of_nonneg h,
      abs_of_pos hu,div_le_iff₀ hu]
    have hm : massiveFrequency 1 k = 1+frequency k := rfl
    linarith only [h',a.upper k,hm]
  let T := torusFourierMultiplier (L:=1) _ (by norm_num : (0:ℝ) ≤ 2) hc
  have he : Screen.corr a s u - (s⁻¹:ℝ) • (u:UnitTorusL2) =
      T (bareDomainOperator 1 u) := by
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    unfold T
    rw [map_sub,lp.coeFn_sub,Pi.sub_apply,Screen.corr_repr a hs,
      ← Complex.coe_smul,map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,
      torusFourierMultiplier_repr,bareDomainOperator_repr,← mul_assoc,← Complex.ofReal_mul]
    rw [show c k * massiveFrequency 1 k = correctionSymbol s (a.ω k) - s⁻¹ from
      div_mul_cancel₀ _ (massiveFrequency_pos zero_lt_one k).ne',Complex.ofReal_sub,sub_mul]
  rw [he]
  exact T.le_of_opNorm_le (torusFourierMultiplier_norm_le _ _ _) _

theorem smoothed (ha : 0 < α) (hs : 0 < s) (hu : s ≤ 1) (u : UnitTorusL2) :
    ∃ y : UnitTorusDomain, (y:UnitTorusL2) = terminalSmoothing α s ha.le hs u ∧
      s*‖bareDomainOperator 1 y‖ ≤ (1+α⁻¹)*‖u‖ := by
  let c (k : Grid 4) := massiveFrequency 1 k * Real.exp (-(α*s*frequency k))
  have hc (k : Grid 4) : ‖(c k:ℂ)‖ ≤ (1+α⁻¹)/s := by
    have hf : 0 ≤ frequency k := squareSum_nonneg _
    have h₀ : 0 < c k := mul_pos (massiveFrequency_pos zero_lt_one _) (Real.exp_pos _)
    rw [Complex.norm_real,Real.norm_of_nonneg h₀.le,le_div_iff₀ hs]
    have hz : α*s*frequency k * Real.exp (-(α*s*frequency k)) ≤ 1 := by
      rw [Real.exp_neg,← div_eq_mul_inv,div_le_one (Real.exp_pos _)]
      linarith only [Real.add_one_le_exp (α*s*frequency k)]
    have he := mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr
      (show -(α*s*frequency k) ≤ 0 by exact neg_nonpos.mpr (by positivity))) hs.le
    have h₁ := mul_le_mul_of_nonneg_left hz (inv_pos.mpr ha).le
    rw [← mul_assoc,← mul_assoc,← mul_assoc,inv_mul_cancel₀ ha.ne',one_mul] at h₁
    unfold c
    rw [show massiveFrequency 1 k = 1+frequency k by rfl]
    linarith only [h₁,he,hu]
  let T := torusFourierMultiplier (L:=1) _ (by positivity : 0 ≤ (1+α⁻¹)/s) hc
  let y := Graph.ofSource (T u)
  have he : bareDomainOperator 1 y = T u := Graph.bare_ofSource _
  refine ⟨y,?_,?_⟩
  · apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (massiveFrequency_pos zero_lt_one k).ne')
    rw [← bareDomainOperator_repr,he]
    unfold T
    rw [torusFourierMultiplier_repr,terminalSmoothing_repr,← mul_assoc,← Complex.ofReal_mul]
    rfl
  · rw [he]
    refine (mul_le_mul_of_nonneg_left (T.le_of_opNorm_le
      (torusFourierMultiplier_norm_le _ _ _) u) hs.le).trans_eq ?_
    rw [← mul_assoc,mul_div_cancel₀ _ hs.ne']

end HalfMask
end Critical.Shield.Alarm
