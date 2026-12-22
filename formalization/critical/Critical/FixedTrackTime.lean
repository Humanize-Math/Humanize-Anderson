import Critical.TransitFreezeOrigin
import Critical.AlarmMassGreen
import Critical.ContactBridgeSymbol

/-! Continuity in the observation scale of the three pinned screen operators. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Lens
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open Trajectory.FirstContact RealAxis.HeatSymbol
open scoped FixedMass NNReal Topology InnerProductSpace
local instance fixedTrackTimeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 175000



namespace FixedTrack
open Screen
open Alarm.Mass
variable (a : RealAxis.HeatSymbol) {s t : ℝ}


theorem correction_cont (ht : 0 < t) : ContinuousAt (corr a) t := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have h : Tendsto (fun u : ℝ => (4/(t/2)^2) * |u-t|) (𝓝 t) (𝓝 0) := by
    simpa using ((continuous_const.mul (continuous_id.sub continuous_const).abs :
      Continuous (fun u : ℝ => (4/(t/2)^2) * |u-t|)).tendsto t)
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ h
  filter_upwards [le_mem_nhds (half_lt_self ht)] with u hu
  rcases le_total t u with htu|hut
  · rw [norm_sub_rev,abs_of_nonneg (sub_nonneg.mpr htu)]
    exact (corr_norm_sub_le a ht htu).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_left₀ (half_pos ht).le (half_le_self ht.le) _)) (sub_nonneg.mpr htu))
  rw [abs_of_nonpos (sub_nonpos.mpr hut),neg_sub]
  exact (corr_norm_sub_le a ((half_pos ht).trans_le hu) hut).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_left₀ (half_pos ht).le hu _)) (sub_nonneg.mpr hut))

theorem time_cont : Continuous time := by unfold time;fun_prop

theorem short_cont : Continuous a.shortGreen := by
  have hh : Continuous (fun x => green a (radiusTime x)) :=
    continuous_iff_continuousAt.mpr fun x => (deriv_green a x).continuousAt
  have he : a.shortGreen = fun x => green a (radiusTime (-x)) := by
    funext x
    rw [Alarm.Mass.green,radiusTime,Real.sqrt_sq (Real.exp_pos _).le,Real.log_exp,neg_neg]
  rw [he]
  exact hh.comp continuous_id.neg

theorem L_cont : Continuous a.L := by
  have he : a.L = fun x => corr a (time x) := by
    funext x
    rw [time,corr_radius _ (Real.exp_pos _),Real.log_exp,neg_neg]
  rw [he]
  exact continuous_iff_continuousAt.mpr fun x =>
    (correction_cont a (time_pos x)).comp time_cont.continuousAt

theorem double_corr (s : ℝ) : a.F s = corr a (time s/2) - corr a (time s) := by
  ext u : 1
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [F,torusFourierMultiplier_repr,ContinuousLinearMap.sub_apply,map_sub,lp.coeFn_sub,
    Pi.sub_apply,corr_repr _ (half_pos (time_pos _)),corr_repr _ (time_pos _),bridge,
    Contact.half_correction (time_pos _) (a.pos _),Complex.ofReal_sub,sub_mul]

theorem F_cont : Continuous a.F := by
  rw [funext (double_corr a)]
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have hs : Tendsto (fun u => time u/2) (𝓝 x) (𝓝 (time x/2)) := (time_cont.tendsto x).div_const 2
  exact ((correction_cont a (half_pos (time_pos x))).tendsto.comp hs).sub
    ((correction_cont a (time_pos x)).tendsto.comp (time_cont.tendsto x))

end FixedTrack
end Critical.Shield.Method.Vary.Lens
