import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Passing a bounded nonlinear test through the L¹ part of the rare
weak equation. -/

open Filter Function MeasureTheory Set
open scoped Topology

noncomputable section
namespace FixedMass

set_option maxHeartbeats 350000

theorem tendsto_integral_L1_mul_bounded_test_of_ae
    {X : Type*} [MeasurableSpace X] {ν : Measure X}
    (F : ℕ → X → ℝ) (F₀ : X → ℝ) (hF : ∀ n, Integrable (F n) ν) (hF₀ : Integrable F₀ ν)
    (hL1 : Tendsto (fun n => ∫ x,‖F n x-F₀ x‖ ∂ν) atTop (𝓝 0))
    (u : ℕ → X → ℝ) (u₀ : X → ℝ) (hU : ∀ n, AEStronglyMeasurable (u n) ν)
    (hu : ∀ᵐ x ∂ν, Tendsto (fun n => u n x) atTop (𝓝 (u₀ x)))
    {g : ℝ → ℝ} (hg : Continuous g) {K : ℝ} (hK : 0 ≤ K) (hBound : ∀ t, ‖g t‖ ≤ K) :
    Tendsto (fun n => ∫ x,F n x*g (u n x) ∂ν) atTop (𝓝 (∫ x,F₀ x*g (u₀ x) ∂ν)) := by
  have hI {G : X → ℝ} (hG : Integrable G ν) (n : ℕ) : Integrable (fun x => G x*g (u n x)) ν := by
    refine (hG.norm.const_mul K).mono' (hG.aestronglyMeasurable.mul
      (hg.comp_aestronglyMeasurable (hU n))) (.of_forall fun x => ?_)
    rw [norm_mul,mul_comm K]
    exact mul_le_mul_of_nonneg_left (hBound _) (norm_nonneg _)
  have hMain : Tendsto (fun n => ∫ x,F₀ x*g (u n x) ∂ν) atTop (𝓝 (∫ x,F₀ x*g (u₀ x) ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => K*‖F₀ x‖)
      (.of_forall fun n => (hI hF₀ n).aestronglyMeasurable)
      (.of_forall fun n => .of_forall fun x => ?_) (hF₀.norm.const_mul K)
      (hu.mono fun x hx => ((hg.tendsto (u₀ x)).comp hx).const_mul (F₀ x))
    change ‖F₀ x*g (u n x)‖ ≤ K*‖F₀ x‖
    rw [norm_mul,mul_comm K]
    exact mul_le_mul_of_nonneg_left (hBound _) (norm_nonneg _)
  have hErrBound (n : ℕ) :
      ‖∫ x,(F n x-F₀ x)*g (u n x) ∂ν‖ ≤ K*(∫ x,‖F n x-F₀ x‖ ∂ν) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_const_mul]
    refine integral_mono_ae (hI ((hF n).sub hF₀) n).norm (((hF n).sub hF₀).norm.const_mul K)
      (.of_forall fun x => ?_)
    change ‖(F n x-F₀ x)*g (u n x)‖ ≤ K*‖F n x-F₀ x‖
    rw [norm_mul,mul_comm K]
    exact mul_le_mul_of_nonneg_left (hBound _) (norm_nonneg _)
  have hErr : Tendsto (fun n => ∫ x,(F n x-F₀ x)*g (u n x) ∂ν) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    have h := hL1.const_mul K
    rw [mul_zero] at h
    filter_upwards [h.eventually (Iio_mem_nhds hε)] with n hn
    rw [dist_zero_right]
    exact (hErrBound n).trans_lt hn
  have hSum := hMain.add hErr
  rw [add_zero] at hSum
  refine hSum.congr' (.of_forall fun n => ?_)
  change (∫ x,F₀ x*g (u n x) ∂ν)+(∫ x,(F n x-F₀ x)*g (u n x) ∂ν) = _
  have hErrI : Integrable (fun x => (F n x-F₀ x)*g (u n x)) ν := hI ((hF n).sub hF₀) n
  rw [← integral_add (hI hF₀ n) hErrI]
  exact integral_congr_ae (.of_forall fun x => by ring)

end FixedMass
