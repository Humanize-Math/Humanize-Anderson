import Critical.ContactBridgeInterpolation

/-! Interpolating the near fourth moment with clustering at large
separation. The factor g^(1/64) remains after spatial integration. -/
noncomputable section
namespace Critical.Stay.Source.EndpointKernel
open PAM4D FixedMass MeasureTheory Filter Topology
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 370000
set_option maxRecDepth 2200

variable {g w A B d z : ℝ}

theorem factor_small (hg : 0 < g) : (factor g*g)^4 = g^(127/32:ℝ) := by
  rw [factor,Real.inv_rpow hg.le,← Real.rpow_neg hg.le,
    ← Real.rpow_add_one hg.ne',← Real.rpow_mul_natCast hg.le]
  norm_num

theorem interpolate_four (hg : 0 < g) (hd : 0 ≤ d) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hi : z ≤ A*(factor g*g)^4) (ho : z ≤ B*d^254) :
    z ≤ (A+B)*g^(1/64:ℝ)*g^(63/16:ℝ)*d := by
  have he : g^(1/64:ℝ)*g^(63/16:ℝ) = g^(253/64:ℝ) := by
    rw [← Real.rpow_add hg]
    norm_num
  rw [mul_assoc (A+B) _ (g^(63/16:ℝ)),he]
  by_cases hh : d ≤ g^(1/64:ℝ)
  · have hx : d^253 ≤ g^(253/64:ℝ) := by
      refine (pow_le_pow_left₀ hd hh 253).trans_eq ?_
      rw [← Real.rpow_mul_natCast hg.le]
      norm_num
    rw [show (254:ℕ) = 253+1 by rfl,pow_succ] at ho
    refine ho.trans ?_
    rw [← mul_assoc B]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (show B ≤ A+B from le_add_of_nonneg_left hA) hx
      (by positivity) (by positivity)) hd
  rw [factor_small hg,show (127/32:ℝ) = 253/64 + 1/64 by norm_num,
    Real.rpow_add hg,← mul_assoc] at hi
  exact hi.trans (mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB)
    (by positivity)) (le_of_not_ge hh) (by positivity) (by positivity))

theorem paid_four (A B C : ℝ) :
    ∀ᶠ g : ℝ in 𝓝[>] 0, (A+B)*g^(1/64:ℝ)*C^7 ≤ 1 := by
  have hc : Continuous (fun g : ℝ => g^(1/64:ℝ)) :=
    continuous_id.rpow_const (fun _ => Or.inr (by norm_num))
  have hl : Tendsto (fun g => g^(1/64:ℝ)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [ContinuousWithinAt, Real.zero_rpow (by norm_num : (1/64:ℝ) ≠ 0)] using
      hc.continuousWithinAt (s := Set.Ioi 0) (x := 0)
  have he := (hl.const_mul (A+B)).mul_const (C^7)
  rw [mul_zero,zero_mul] at he
  exact he.eventually (ge_mem_nhds zero_lt_one)

end Critical.Stay.Source.EndpointKernel
