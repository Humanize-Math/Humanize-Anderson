import Critical.FastThetaProjection
import Critical.ClockDet

noncomputable section
namespace Critical.LinearFlow.Meter.Trace
open Set MeasureTheory Filter Topology PAM4D FixedMass Shield.Alarm.Mass
open scoped FixedMass
local instance fastThetaOriginOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 470000
local notation "I" => Grid 4
variable {s t x y A B : ℝ} {a L : Coordinates.Kinetic}

open Trajectory.Body Trajectory.Body.Link

theorem root_zero : root 0 = 1 := by
  have he : G (0,0,0) = 1 := by ext i j; simp [G]
  rw [root,he,Matrix.det_one,Real.sqrt_one]

theorem root_remainder (h : |t| *‖L‖ ≤ 1/32) :
    |root (t • L) - (1+t*trMark L/2)| ≤ 214*(|t| *‖L‖)^2 := by
  let V : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j => t*L (index i j)
  have he : G (0,0,t • L) = 1+V := by
    ext i j
    simp [G,V]
  have hv : V.trace = t*trMark L := by
    simp [V,Matrix.trace,Matrix.diag_apply,trMark,Finset.mul_sum]
  rw [root,he,← hv]
  refine TwoLoop.Endpoint.sqrt_det_remainder (by positivity) h (fun i j => ?_)
  rw [show V i j = t*L (index i j) from rfl,abs_mul]
  exact mul_le_mul_of_nonneg_left ((Real.norm_eq_abs _).ge.trans
    (norm_le_pi_norm _ _)) (abs_nonneg _)

theorem root_derivative (L : Coordinates.Kinetic) :
    HasDerivAt (fun t : ℝ => root (t • L)) (trMark L/2) 0 := by
  rw [hasDerivAt_iff_tendsto_slope,tendsto_iff_norm_sub_tendsto_zero]
  have ht : Tendsto (fun t : ℝ => |t| *‖L‖) (𝓝[≠] (0:ℝ)) (𝓝 0) := by
    simpa only [abs_zero,zero_mul] using
      (((continuous_id' : Continuous (fun t : ℝ => t)).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := {0}ᶜ))).abs.mul_const ‖L‖
  have hc : Tendsto (fun t : ℝ => 214*(|t| *‖L‖)*‖L‖) (𝓝[≠] (0:ℝ)) (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using (ht.const_mul (214:ℝ)).mul_const ‖L‖
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hc
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/32)),
    self_mem_nhdsWithin] with t hu ht'
  have hn : t ≠ 0 := ht'
  rw [slope_def_field,sub_zero,zero_smul,root_zero,Real.norm_eq_abs,
    show (root (t • L)-1)/t-trMark L/2 =
      (root (t • L)-(1+t*trMark L/2))/t by field_simp; ring,
    abs_div,div_le_iff₀ (abs_pos.mpr hn)]
  exact (root_remainder hu.le).trans_eq (by ring)

theorem leading_zero : leading 0 = 8*target none := by
  rw [leading,root_zero,target,continuum]
  field_simp
  ring

theorem leadingMark_zero (L : Coordinates.Kinetic) :
    leadingMark 0 L = 8*target (some L) := by
  have ha := leading_smooth (a := 0) (by rw [norm_zero]; exact radius_pos.le)
  have hg : HasDerivAt (fun t : ℝ => t • L) L 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0:ℝ)).smul_const L
  have hf : HasDerivAt (fun t : ℝ => leading (t • L)) (leadingMark 0 L) 0 := by
    have hh : DifferentiableAt ℝ leading ((0:ℝ) • L) := by simpa using ha
    simpa only [Function.comp_def,zero_smul,leadingMark] using
      hh.hasFDerivAt.comp_hasDerivAt 0 hg
  have he := ((root_derivative L).const_mul (2*Real.pi^2)).inv
    (by rw [zero_smul,root_zero]; positivity)
  rw [hf.unique he,target,continuum,zero_smul,root_zero]
  field_simp
  ring

end Critical.LinearFlow.Meter.Trace
