import FixedMass.CoreStripPhysicalRates
import FixedMass.NonlinearGeometricScaleTail

/-! The two scalar terms in the relative nonlinear remainder converge to
zero in the small-deviation regime of v9, §5.2. -/

open Filter Function Set
open scoped Topology

noncomputable section
namespace FixedMass

theorem tendsto_mul_nonlinear_small_log_power (k : ℕ) :
    Tendsto (fun z : ℝ ↦ z*(1+|Real.log z|)^k) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let t (z : ℝ) := 1-Real.log z
  have ht₀ := tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have ht : Tendsto t (𝓝[>] (0:ℝ)) atTop := by
    simpa only [t,sub_eq_add_neg,Function.comp_def] using tendsto_atTop_add_const_left _ (1:ℝ) ht₀
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp ht).const_mul (Real.exp 1)
  rw [mul_zero] at h
  refine h.congr' ?_
  have hpos : ∀ᶠ z : ℝ in 𝓝[>] 0, 0 < z := self_mem_nhdsWithin
  have hUpper : ∀ᶠ z : ℝ in 𝓝[>] 0, z < 1 :=
    (eventually_lt_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hpos,hUpper] with z hz hz₁
  change Real.exp 1*(t z^k*Real.exp (-(t z))) = z*(1+|Real.log z|)^k
  rw [abs_of_nonpos (Real.log_nonpos hz.le hz₁.le),← sub_eq_add_neg]
  change Real.exp 1*(t z^k*Real.exp (-(t z))) = z*t z^k
  calc
    _ = t z^k*Real.exp (1-t z) := by rw [Real.exp_sub,Real.exp_neg]; ring
    _ = _ := by dsimp only [t]; rw [show 1-(1-Real.log z) = Real.log z by ring,Real.exp_log hz]; ring

theorem tendsto_nonlinear_relative_remainder_envelope
    {ι : Type*} {l : Filter ι} (L z : ι → ℝ)
    (hL : Tendsto L l atTop) (hz : Tendsto z l (𝓝[>] (0:ℝ))) (p k : ℕ) :
    Tendsto (fun i ↦ (1+Real.log (L i))^p/Real.sqrt (L i) + z i*(1+|Real.log (z i)|)^k) l (𝓝 0) := by
  have h₀ := (tendsto_coarse_logPower_mul_rpow p (show (1:ℝ)/4 ≤ 1/2 by norm_num)).comp hL
  have h₁ := (tendsto_mul_nonlinear_small_log_power k).comp hz
  have hEq : (fun i ↦ (1+Real.log (L i))^p*(L i)^(-(1/2:ℝ))) =ᶠ[l]
      (fun i ↦ (1+Real.log (L i))^p/Real.sqrt (L i)) := by
    filter_upwards [hL (eventually_ge_atTop (0:ℝ))] with i hi
    simp only [Real.sqrt_eq_rpow,Real.rpow_neg (show 0 ≤ L i from hi),div_eq_mul_inv]
  rw [← zero_add (0:ℝ)]
  exact (h₀.congr' hEq).add h₁

end FixedMass
