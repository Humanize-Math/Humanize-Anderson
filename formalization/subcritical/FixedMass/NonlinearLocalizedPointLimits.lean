import FixedMass.NonlinearRelativeRemainderLimit
import FixedMass.PhysicalNonlinearScheduleGeometry

/-! On the separations that can exceed the physical rough threshold, the
polynomial weight preserves the little-oh estimate of the nonlinear term. -/

open Filter Function Set
open scoped Topology

noncomputable section
namespace FixedMass

set_option maxHeartbeats 650000 in
theorem tendsto_weighted_smallThreshold_nonlinear_remainder
    {ι : Type*} {l : Filter ι} (L z d : ι → ℝ)
    (hL : Tendsto L l atTop) (hz : Tendsto z l (𝓝[>] (0:ℝ)))
    {B strength : ℝ} (hB : 0 ≤ B) (hstrength : 0 < strength) {k₀ : ℕ} (hk₀ : 1 ≤ k₀)
    (hScale : ∀ᶠ i in l, roughThreshold strength (L i) k₀ ≤ z i)
    (hDist : ∀ᶠ i in l, 0 ≤ d i ∧ d i ≤ B*(1+|Real.log (z i)|))
    (p k : ℕ) :
    Tendsto (fun i ↦ (1+d i)^16*((1+Real.log (L i))^p/Real.sqrt (L i) +
      z i*(1+|Real.log (z i)|)^k)) l (𝓝 0) := by
  let A := 1+|Real.log (1:ℝ)|+20+|Real.log strength|+1/2
  let D := ((1+B)*A)^16
  let E := (1+B)^16
  have hU₀' := (tendsto_coarse_logPower_mul_rpow (p+16) (show (1:ℝ)/4 ≤ 1/2 by norm_num)).comp hL
  have hU₀ := hU₀'.const_mul D
  have hEq : (fun i ↦ D*((1+Real.log (L i))^(p+16)*(L i)^(-(1/2:ℝ)))) =ᶠ[l]
      (fun i ↦ D*((1+Real.log (L i))^(p+16)/Real.sqrt (L i))) := by
    filter_upwards [hL (eventually_ge_atTop (0:ℝ))] with i hi
    simp only [Real.sqrt_eq_rpow,Real.rpow_neg (show 0 ≤ L i from hi),div_eq_mul_inv]
  have hU₁ := ((tendsto_mul_nonlinear_small_log_power (k+16)).comp hz).const_mul E
  have hU := (hU₀.congr' hEq).add hU₁
  rw [mul_zero,mul_zero,zero_add] at hU
  have hzPos : ∀ᶠ i in l, 0 < z i := hz self_mem_nhdsWithin
  have hz₁ : ∀ᶠ i in l, z i ≤ 1 :=
    (hz.mono_right nhdsWithin_le_nhds) (Iic_mem_nhds (show (0:ℝ) < 1 by norm_num))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU ?_ ?_
  · filter_upwards [hL (eventually_ge_atTop (1:ℝ)),hzPos,hDist] with i hi hzi hdi
    have hlog := Real.log_nonneg hi
    have hd := hdi.1
    positivity
  · filter_upwards [hL (eventually_ge_atTop (1:ℝ)),hz₁,hzPos,hScale,hDist] with i hi hzi hzp hs hd
    let ell := 1+Real.log (L i)
    let ζ := 1+|Real.log (z i)|
    have hell : 0 ≤ ell := add_nonneg zero_le_one (Real.log_nonneg hi)
    have hζ : 0 ≤ ζ := by dsimp only [ζ]; positivity
    have hBound : ζ ≤ A*ell := by
      have hq : (1:ℝ)*L i^(-(20:ℝ)) ≤ 1 := by
        rw [one_mul]
        exact Real.rpow_le_one_of_one_le_of_nonpos hi (by norm_num)
      simpa only [A,ell,ζ,Real.log_one,abs_zero,add_zero] using
        nonlinear_schedule_logBudget_le hi (show (0:ℝ) < 1 from zero_lt_one) hstrength hq
          (show (1:ℝ) ≤ 1 from le_rfl) hk₀ hs hzi
    have hW : 1+d i ≤ (1+B)*ζ := by
      have hζ₁ : 1 ≤ ζ := le_add_of_nonneg_right (abs_nonneg _)
      have hd' : d i ≤ B*ζ := hd.2
      exact (add_le_add hζ₁ hd').trans_eq (by ring)
    have hW₀ : (1+d i)^16 ≤ D*ell^16 := by
      have h := hW.trans (mul_le_mul_of_nonneg_left hBound (by positivity : 0 ≤ (1+B)))
      refine (pow_le_pow_left₀ (by linarith only [hd.1]) h 16).trans_eq ?_
      dsimp only [D]
      rw [← mul_assoc,mul_pow]
    have hW₁ : (1+d i)^16 ≤ E*ζ^16 := by
      have h := pow_le_pow_left₀ (by linarith only [hd.1]) hW 16
      simpa only [mul_pow,E] using h
    change (1+d i)^16*(ell^p/Real.sqrt (L i)+z i*ζ^k) ≤
      D*(ell^(p+16)/Real.sqrt (L i))+E*(z i*ζ^(k+16))
    rw [mul_add]
    calc
      _ ≤ (D*ell^16)*(ell^p/Real.sqrt (L i))+(E*ζ^16)*(z i*ζ^k) :=
        add_le_add (mul_le_mul_of_nonneg_right hW₀ (div_nonneg (pow_nonneg hell _) (Real.sqrt_nonneg _)))
          (mul_le_mul_of_nonneg_right hW₁ (mul_nonneg hzp.le (pow_nonneg hζ _)))
      _ = _ := by
        rw [pow_add ell p 16,pow_add ζ k 16]
        simp only [div_eq_mul_inv]
        ac_rfl

end FixedMass
