import FixedMass.CoreStripVarianceAlmostSure

/-! Passing from the finite core/strip bound to the normalized
moderate-deviation coefficient of §5.1. -/

open Filter Function
open scoped Topology

noncomputable section
namespace FixedMass

theorem eventually_normalized_log_mgf_core_strip_le
    {I : Type*} {l : Filter I} (L z h δ coreVar stripMoment errBound logMoment : I → ℝ)
    {θ v colours ε : ℝ} (hε : 0 < ε)
    (hL : ∀ᶠ n in l, 0 < L n) (hz : ∀ᶠ n in l, z n ≠ 0)
    (hh : Tendsto h l atTop) (hδ : Tendsto δ l (𝓝 0))
    (hCore : Tendsto (fun n ↦ L n * coreVar n) l (𝓝 v))
    (hStrip : Tendsto (fun n ↦ L n * h n * stripMoment n) l (𝓝 0))
    (hErr : Tendsto (fun n ↦ L n * h n * errBound n ^ 2) l (𝓝 0))
    (hFinite : ∀ᶠ n in l,
      logMoment n ≤ (θ * L n * z n) ^ 2 / 2 * Real.exp (δ n) *
        ((1 - 2 / h n)⁻¹ * coreVar n + (colours*h n)*stripMoment n + h n*errBound n^2)) :
    ∀ᶠ n in l, logMoment n / (L n*z n^2) ≤ θ^2/2*v + ε := by
  have hInv : Tendsto (fun n ↦ (h n)⁻¹) l (𝓝 0) := tendsto_inv_atTop_zero.comp hh
  have hP₀ : Tendsto (fun n ↦ 1 - 2/h n) l (𝓝 1) := by
    simpa only [div_eq_mul_inv,mul_zero,sub_zero] using
      (tendsto_const_nhds.sub (hInv.const_mul (2 : ℝ)))
  have hP : Tendsto (fun n ↦ (1 - 2/h n)⁻¹) l (𝓝 1) := by
    simpa only [inv_one] using hP₀.inv₀ one_ne_zero
  have hC : Tendsto (fun n ↦ (1 - 2/h n)⁻¹ * (L n * coreVar n)) l (𝓝 v) := by
    simpa only [one_mul] using hP.mul hCore
  have hB : Tendsto (fun n ↦ colours * (L n * h n * stripMoment n)) l (𝓝 0) := by
    simpa only [mul_zero] using hStrip.const_mul colours
  let F (n : I) := θ^2/2*Real.exp (δ n) *
    ((1 - 2/h n)⁻¹ * (L n * coreVar n) +
      colours * (L n * h n * stripMoment n) + L n * h n * errBound n^2)
  have hF : Tendsto F l (𝓝 (θ^2/2*v)) := by
    simpa only [F,Real.exp_zero,mul_one,add_zero] using
      (hδ.rexp.const_mul (θ^2/2)).mul ((hC.add hB).add hErr)
  have hClose : ∀ᶠ n in l, F n < θ^2/2*v + ε :=
    hF (Iio_mem_nhds (lt_add_of_pos_right _ hε))
  filter_upwards [hL,hz,hFinite,hClose] with n hn hzn hB hN
  refine (div_le_div_of_nonneg_right hB (by positivity)).trans ?_
  refine le_trans (le_of_eq ?_) hN.le
  dsimp only [F]
  field_simp [hn.ne',hzn]
  <;> ring

end FixedMass
