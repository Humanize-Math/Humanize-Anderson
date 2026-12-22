import Critical.TransitTangentTest

/-! A moving family of cylinder tests with a common gradient modulus. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Lens
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open Trajectory.FirstContact RealAxis.HeatSymbol
open scoped FixedMass NNReal Topology InnerProductSpace
local instance fixedTrackUniformInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 175000



namespace FixedTrack
open Screen
open Alarm.Mass
open RealAxis (Controlled)


variable {f : Fourier → ℝ} {a b x v : Fourier} {Z : ℝ}

theorem taylor (hf : Controlled Z f) (a b x : Fourier) :
    ‖f a-f b - fderiv ℝ f x (a-b)‖ ≤
      Real.exp (30*Z) * (dist a x + dist b x) * ‖a-b‖ := by
  let L := fderiv ℝ f x
  let K := Real.exp (30*Z)
  let r := dist a x + dist b x
  have hh (u : Fourier) : DifferentiableAt ℝ f u :=
    hf.smooth.differentiable (by simp) u
  have hd (u : Fourier) : HasFDerivAt (fun z => f z-L z) (fderiv ℝ f u-L) u :=
    (hh u).hasFDerivAt.sub L.hasFDerivAt
  have hb (u : Fourier) (hu : u ∈ Metric.closedBall x r) :
      ‖fderiv ℝ (fun z => f z-L z) u‖ ≤ K*r := by
    rw [(hd u).fderiv]
    exact (hf.gradient _ _).trans (mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hu)
      (Real.exp_pos _).le)
  have he := (convex_closedBall x r).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (hd z).differentiableAt) hb
    (Metric.mem_closedBall.mpr (le_add_of_nonneg_left dist_nonneg) : b ∈ Metric.closedBall x r)
    (Metric.mem_closedBall.mpr (le_add_of_nonneg_right dist_nonneg) : a ∈ Metric.closedBall x r)
  rw [map_sub,sub_sub_sub_comm]
  exact he

theorem derivative_size (hf : Controlled Z f) (x v : Fourier) :
    ‖fderiv ℝ f x v‖ ≤ ‖v‖ := by
  have hl : LipschitzWith 1 f := LipschitzWith.of_dist_le_mul fun x y => by
    simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using hf.lip x y
  have hh : ‖fderiv ℝ f x‖ ≤ 1 := norm_fderiv_le_of_lipschitz ℝ hl
  exact ((fderiv ℝ f x).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hh)

theorem chord_test {θ : ℕ → ℝ} {u w : ℕ → Fourier} {g : ℕ → Fourier → ℝ} {t : ℕ → ℝ}
    (h : Chord θ u w x v) (ht : Tendsto t atTop (𝓝 Z)) (hf : ∀ n, Controlled (t n) (g n)) :
    Tendsto (fun n => (g n (u n) - g n (w n)) / θ n - fderiv ℝ (g n) x v)
      atTop (𝓝 0) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  let d (n : ℕ) := dist (u n) x + dist (w n) x
  have hd : Tendsto d atTop (𝓝 0) := by
    simpa [d] using ((h.fst.dist (tendsto_const_nhds (x:=x))).add
      (h.snd.dist (tendsto_const_nhds (x:=x))))
  have he := ((((Real.continuous_exp.continuousAt.tendsto.comp (ht.const_mul (30:ℝ))).mul hd).mul_const (‖v‖+1)).add
    (tendsto_iff_norm_sub_tendsto_zero.mp h.vel))
  rw [mul_zero,zero_mul,zero_add] at he
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ he
  filter_upwards [h.ne,h.bound] with n hn hb
  let L := fderiv ℝ (g n) x
  let y := (θ n)⁻¹ • (u n-w n)
  have hi : ‖(g n (u n)-g n (w n))/θ n - L y‖ ≤
      Real.exp (30*t n)*d n*(‖v‖+1) := by
    unfold y L
    rw [map_smul,smul_eq_mul,← div_eq_inv_mul,← sub_div,norm_div,Real.norm_eq_abs (θ n),
      div_le_iff₀ (abs_pos.mpr hn)]
    exact (taylor (hf n) _ _ _).trans ((mul_le_mul_of_nonneg_left hb
      (by unfold d; positivity : 0 ≤ Real.exp (30*t n) * d n)).trans_eq (by ring))
  have hv : ‖L y - L v‖ ≤ ‖y-v‖ := by
    rw [← map_sub];exact derivative_size (hf n) _ _
  rw [sub_zero]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (L y) _).trans (add_le_add hi hv)

end FixedTrack
end Critical.Shield.Method.Vary.Lens
