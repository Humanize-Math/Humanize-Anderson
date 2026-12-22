import Critical.AlarmBridgeFast
import Critical.LinearAnchor

noncomputable section
namespace Critical.LinearFlow
open Set MeasureTheory Filter Coordinates Topology
open scoped NNReal
set_option maxHeartbeats 320000

variable {N K W δ D r : ℝ} {a : Kinetic} {v z y : Fast} {M : ℝ → Kinetic → Fast}

namespace Meter
open Trajectory.Body Trajectory.Body.Link

/-- Input is (N times the variance, upper triangle of the measured
kinetic matrix minus the identity). Output is (clock/N, kinetic part). -/
def coordinates (x : Fast) : Fast := (2*Real.pi^2*root x.2 / x.1,x.2)

theorem measured_clock {b : ℝ} (hn : 0 < N) (a : Kinetic) :
    (N • coordinates (N*b,a)).1 = 2*Real.pi^2*Real.sqrt (G (0,0,a)).det / b := by
  change N*(2*Real.pi^2*root a / (N*b)) = _
  rw [← mul_div_assoc,mul_div_mul_left _ _ hn.ne']
  rfl

theorem radius_exists : ∃ r : ℝ, 0 < r ∧ ∀ x : Kinetic, ‖x‖ ≤ r → 0 < root x := by
  have he : G (0,0,0) = 1 := by ext i j; simp [G]
  have h : 0 < root 0 := by rw [root,he,Matrix.det_one,Real.sqrt_one]; exact zero_lt_one
  obtain ⟨ε,hε,he'⟩ := Metric.mem_nhds_iff.mp
    (root_cont.continuousAt.eventually (lt_mem_nhds h))
  refine ⟨ε/2,half_pos hε,fun x hx => he' ?_⟩
  rw [Metric.mem_ball,dist_zero_right]
  exact hx.trans_lt (half_lt_self hε)

def radius := radius_exists.choose

theorem radius_pos : 0 < radius := radius_exists.choose_spec.1

def box (D : ℝ) : Set Fast :=
  Icc (1/D) D ×ˢ Metric.closedBall (0:Kinetic) radius

theorem compact (D : ℝ) : IsCompact (box D) :=
  isCompact_Icc.prod (isCompact_closedBall _ _)

theorem convex (D : ℝ) : Convex ℝ (box D) :=
  (convex_Icc _ _).prod (convex_closedBall _ _)

private theorem det_smooth (x : Fast) :
    ContDiffAt ℝ 2 (fun z : Fast => (G (0,0,z.2)).det) x := by
  have he (a b : Fin 4) : ContDiffAt ℝ 2 (fun z : Fast => G (0,0,z.2) a b) x := by
    simp only [G,Matrix.of_apply]
    exact contDiffAt_const.add
      ((ContinuousLinearMap.proj (index a b) : Kinetic →L[ℝ] ℝ).contDiff.contDiffAt.comp _
        contDiffAt_snd)
  simp_rw [Matrix.det_apply',Fin.prod_univ_four]
  apply ContDiffAt.sum
  intro i _
  exact contDiffAt_const.mul ((((he _ _).mul (he _ _)).mul (he _ _)).mul (he _ _))

theorem smooth (hd : 0 < D) {x : Fast} (hx : x ∈ box D) :
    ContDiffAt ℝ 2 coordinates x := by
  have hp : 0 < x.1 := (one_div_pos.mpr hd).trans_le hx.1.1
  have hr := Metric.mem_closedBall.mp hx.2
  rw [dist_zero_right] at hr
  have he : 0 < (G (0,0,x.2)).det := Real.sqrt_pos.mp (radius_exists.choose_spec.2 x.2 hr)
  exact ((contDiffAt_const.mul ((det_smooth x).sqrt he.ne')).div contDiffAt_fst hp.ne').prodMk
    contDiffAt_snd

def tangent := fderiv ℝ coordinates

theorem tangent_smooth (hd : 0 < D) {x : Fast} (hx : x ∈ box D) :
    ContDiffAt ℝ 1 tangent x := (smooth hd hx).fderiv_right (by norm_num)

structure Control (D C : ℝ) : Prop where
  positive : 0 < D
  large : 1 ≤ C
  bound : ∀ x ∈ box D, ‖tangent x‖ ≤ C
  mixed : ∀ x ∈ box D, ‖fderiv ℝ tangent x‖ ≤ C

private theorem bounded {F : Type} [NormedAddCommGroup F] (f : Fast → F)
    (h : ContinuousOn f (box D)) : ∃ b : ℝ, ∀ x ∈ box D, ‖f x‖ ≤ b :=
  (compact D).exists_bound_of_continuousOn h

theorem control_exists (hd : 0 < D) : ∃ C : ℝ, Control D C := by
  obtain ⟨A,hA⟩ := (compact D).exists_bound_of_continuousOn
    (show ContinuousOn tangent (box D) from
      fun _ hx => (tangent_smooth hd hx).continuousAt.continuousWithinAt)
  let T : Fast → Fast →L[ℝ] (Fast →L[ℝ] Fast) := fderiv ℝ tangent
  have h₂ : ContinuousOn T (box D) :=
    fun _ hx => ((tangent_smooth hd hx).fderiv_right (m := 0)
      (by simp)).continuousAt.continuousWithinAt
  obtain ⟨B,hB⟩ := bounded (F := Fast →L[ℝ] Fast →L[ℝ] Fast) T h₂
  refine ⟨max 1 (max A B),hd,le_max_left _ _,?_,?_⟩
  · exact fun x hx => (hA x hx).trans ((le_max_left _ _).trans (le_max_right _ _))
  exact fun x hx => (hB x hx).trans ((le_max_right _ _).trans (le_max_right _ _))

variable {C : ℝ} {x y : Fast} (h : Control D C)

include h in
theorem Control.change (hx : x ∈ box D) (hy : y ∈ box D) :
    ‖coordinates x-coordinates y‖ ≤ C*‖x-y‖ :=
  (convex D).norm_image_sub_le_of_norm_fderiv_le
    (fun _ hz => (smooth h.positive hz).differentiableAt (by norm_num)) h.bound hy hx

include h in
theorem Control.velocity (hx : x ∈ box D) (hy : y ∈ box D) :
    ‖tangent x-tangent y‖ ≤ C*‖x-y‖ :=
  (convex D).norm_image_sub_le_of_norm_fderiv_le
    (fun _ hz => (tangent_smooth h.positive hz).differentiableAt le_rfl) h.mixed hy hx

end Meter
end Critical.LinearFlow

