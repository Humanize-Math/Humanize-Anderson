import Critical.FastThetaOrigin

noncomputable section
namespace Critical.LinearFlow.Meter.Trace
open Set MeasureTheory Filter Topology PAM4D FixedMass Shield.Alarm.Mass
open scoped FixedMass
local instance fastThetaNearbyOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 470000
local notation "I" => Grid 4
variable {s t x y A B : ℝ} {a L : Coordinates.Kinetic}

open Trajectory.Body Trajectory.Body.Link

theorem leading_twice (h : ‖a‖ ≤ radius) : ContDiffAt ℝ 2 leading a := by
  have he (i j : Fin 4) : ContDiffAt ℝ 2
      (fun z : Coordinates.Kinetic => G (0,0,z) i j) a := by
    simp only [G,Matrix.of_apply]
    exact contDiffAt_const.add
      ((ContinuousLinearMap.proj (index i j) : Coordinates.Kinetic →L[ℝ] ℝ).contDiff.contDiffAt)
  have hc : ContDiffAt ℝ 2 (fun z : Coordinates.Kinetic => (G (0,0,z)).det) a := by
    simp_rw [Matrix.det_apply',Fin.prod_univ_four]
    apply ContDiffAt.sum
    intro i _
    exact contDiffAt_const.mul ((((he _ _).mul (he _ _)).mul (he _ _)).mul (he _ _))
  have hh := radius_exists.choose_spec.2 a h
  have hm : 0 < (G (0,0,a)).det := Real.sqrt_pos.mp hh
  have hd : ContDiffAt ℝ 2 root a := hc.sqrt hm.ne'
  exact (contDiffAt_const.mul hd).inv (by positivity : 2*Real.pi^2*root a ≠ 0)

structure Near (A : ℝ) : Prop where
  positive : 0 ≤ A
  value : ∀ a : Coordinates.Kinetic, ‖a‖ ≤ radius → |8*target none-leading a| ≤ A*‖a‖
  derivative : ∀ a : Coordinates.Kinetic, ‖a‖ ≤ radius → ∀ L,
    |8*target (some L)-leadingMark a L| ≤ A*‖a‖*‖L‖

theorem nearby : ∃ A : ℝ, Near A := by
  let Ω := Metric.closedBall (0 : Coordinates.Kinetic) radius
  let F := fderiv ℝ leading
  have h₀ : (0 : Coordinates.Kinetic) ∈ Ω := Metric.mem_closedBall_self radius_pos.le
  have hx (a : Coordinates.Kinetic) : a ∈ Ω ↔ ‖a‖ ≤ radius := by
    unfold Ω
    rw [Metric.mem_closedBall,dist_zero_right]
  have hc : IsCompact Ω := isCompact_closedBall _ _
  have hv : Convex ℝ Ω := convex_closedBall _ _
  have hf (a : Coordinates.Kinetic) (h : a ∈ Ω) : ContDiffAt ℝ 1 F a :=
    (leading_twice ((hx _).mp h)).fderiv_right (by norm_num)
  obtain ⟨A,hA⟩ := hc.exists_bound_of_continuousOn (f := F)
    (fun z hz => (hf z hz).continuousAt.continuousWithinAt)
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn (f := fderiv ℝ F)
    (fun z hz => ((hf z hz).fderiv_right (m := 0)
      (by simp)).continuousAt.continuousWithinAt)
  refine ⟨max A B,⟨(norm_nonneg _).trans ((hA 0 h₀).trans (le_max_left _ _)),?_,?_⟩⟩
  · intro a ha
    have hh := hv.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => leading_smooth ((hx z).mp hz)) hA ((hx _).mpr ha) h₀
    rw [zero_sub,norm_neg,Real.norm_eq_abs,leading_zero] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg a))
  intro a ha L
  have hh := hv.norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hf z hz).differentiableAt le_rfl) hB ((hx _).mpr ha) h₀
  rw [zero_sub,norm_neg] at hh
  rw [←leadingMark_zero,leadingMark,leadingMark,←Real.norm_eq_abs,←ContinuousLinearMap.sub_apply]
  exact (F 0-F a).le_of_opNorm_le (hh.trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg a))) _

end Critical.LinearFlow.Meter.Trace
