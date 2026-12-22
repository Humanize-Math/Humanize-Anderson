import PaperAlignment.CommonPhiLowSymbol

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped ENNReal FixedMass NNReal InnerProductSpace
local instance commonPhiLowFilterFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

open Tangent Alarm
open Gauge.Shot (channel channel_norm channel_apply)
namespace PhiPlane
local notation "unitμ" => (volume : Measure UnitTorus)

namespace Micro
variable {U V P : UnitTorusOperator} {A : Hamiltonian}
  {δ c t M : ℝ} {e : UnitTorusL2} {x u v : UnitTorusDomain}


variable {s : ℝ} {a : RealAxis.HeatSymbol}

theorem low_step (a : RealAxis.HeatSymbol) (hs : 0 < s) (hst : s ≤ t) (u : UnitTorusL2) :
    (t-s) * ‖Mass.heat a t u‖^2 ≤ s*t*price (Screen.corr a s-Screen.corr a t) u := by
  have ht := hs.trans_le hst
  have hp (v : UnitTorusL2) :
      HasSum (fun k : Grid 4 => ‖(torusOperatorFourierBasis 1).repr v k‖^2) (‖v‖^2) := by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,LinearIsometryEquiv.norm_map] using
      lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) ((torusOperatorFourierBasis 1).repr v)
  rw [price,ContinuousLinearMap.sub_apply,inner_sub_left,Complex.sub_re]
  refine hasSum_le (fun k => ?_) ((hp _).mul_left (t-s))
    (((Screen.corr_sum a hs u).sub (Screen.corr_sum a ht u)).mul_left (s*t))
  simp only [Mass.heat_repr a ht,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (freeHeatSymbol_pos _ _).le,mul_pow,←sub_mul,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (corr_step hs hst (a.pos k)) (sq_nonneg _)

theorem low_price (a : RealAxis.HeatSymbol) {g : ℝ} (hs : 0 < s) (hg : 0 < g)
    (ht : (1+g)*s=t) (u : UnitTorusL2) :
    g*‖Mass.heat a t u‖^2 ≤ t*price (Screen.corr a s-Screen.corr a t) u := by
  apply le_of_mul_le_mul_left _ hs
  have hst : s ≤ t := ht ▸ le_mul_of_one_le_left hs.le (by linarith)
  refine le_trans ?_ ((low_step a hs hst u).trans_eq (mul_assoc _ _ _))
  rw [←mul_assoc,show s*g=t-s by linarith only [ht]]

theorem spend_low {g r : ℝ} (a : RealAxis.HeatSymbol)
    (hs : 0 < s) (hg : 0 < g) (ht : (1+g)*s=t) (hd : 0 < δ)
    (x y : UnitTorusL2) (hh : δ*‖y-x‖^2 + t*price (Screen.corr a s-Screen.corr a t) y ≤ r) :
    ‖Mass.heat a t x‖^2 ≤ (2/δ+2/g)*r := by
  have hy := (add_le_add le_rfl (low_price a hs hg ht y)).trans hh
  have hy' := (le_add_of_nonneg_left (mul_nonneg hd.le (sq_nonneg _))).trans hy
  have hx' := (le_add_of_nonneg_right (mul_nonneg hg.le (sq_nonneg _))).trans hy
  have hu : ‖Mass.heat a t x‖ ≤ ‖Mass.heat a t y‖ + ‖y-x‖ := by
    have hc := (Mass.heat a t).le_of_opNorm_le (Mass.norm_heat a t) (y-x)
    rw [map_sub,one_mul] at hc
    have hr := norm_sub_le (Mass.heat a t y) (Mass.heat a t y - Mass.heat a t x)
    rw [sub_sub_cancel] at hr
    exact hr.trans (add_le_add le_rfl hc)
  have he := (le_div_iff₀' hd).mpr hx'
  have hf := (le_div_iff₀' hg).mpr hy'
  rw [add_mul,div_mul_eq_mul_div,div_mul_eq_mul_div, mul_div_assoc,mul_div_assoc]
  linarith only [he,hf,pow_le_pow_left₀ (norm_nonneg _) hu 2,
    sq_nonneg (‖Mass.heat a t y‖-‖y-x‖)]

end Micro
end PhiPlane
end Critical.Shield.Prescribed
