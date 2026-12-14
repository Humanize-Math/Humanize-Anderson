import FixedMass.PhysicalMarkedTestedFlowClockRate
import FixedMass.NonlinearRelativeRemainderLimit

/-! At the microscopic starting cutoff, the Gaussian size of the centered
marked cells cancels the logarithmic large-deviation cost in the threshold. -/

open Filter Function Set
open scoped Topology

noncomputable section
namespace FixedMass

set_option maxHeartbeats 1300000 in
theorem exists_eventually_markedMicroscopic_rate_parameters
    {I : Type*} {l : Filter I} {B γ D J c₀ K H : ℝ}
    (hB : 0 ≤ B) (hγ : 0 < γ) (hD : 0 ≤ D) (hJ : 0 < J)
    (hc₀ : 0 < c₀) (hK : 0 ≤ K) (hH : 0 < H)
    (L q β : I → ℝ) (hL : Tendsto L l atTop) (hq : Tendsto q l (𝓝[>] (0:ℝ)))
    (hLower : ∀ᶠ i in l, c₀*(L i)^(-(20:ℝ)) ≤ q i)
    (hβ : ∀ᶠ i in l, β i*Real.sqrt (L i) ≤ K) :
    ∃ E : I → ℝ, Tendsto E l (𝓝 0) ∧ ∀ᶠ i in l,
      ∃ (n₀ τ : ℝ), 1 ≤ n₀ ∧ 0 ≤ τ ∧
        B*H*(Real.exp (-(γ*n₀))+n₀^4*(q i)^2*β i*Real.sqrt τ) ≤ E i ∧
        2*D*n₀^4*Real.exp (-τ) ≤ Real.exp (-(J*L i)) := by
  have hB' : 0 ≤ B*(1+K) := by positivity
  have hD' : 0 ≤ 2*D/H := by positivity
  obtain ⟨C,hC,hPar⟩ := exists_eventually_markedClockWindow_rate_parameters
    hB' hγ hD' hJ hc₀ (show (0:ℝ) ≤ 1 by norm_num)
  let E (i : I) := C*H*((1+|Real.log (q i)|)^4*(q i)^2+(q i)^3)
  have hq₀ := hq.mono_right nhdsWithin_le_nhds
  have hMain : Tendsto (fun i ↦ (1+|Real.log (q i)|)^4*(q i)^2) l (𝓝 0) := by
    have h := ((tendsto_mul_nonlinear_small_log_power 4).comp hq).mul hq₀
    rw [mul_zero] at h
    refine h.congr (fun i ↦ ?_)
    dsimp only [Function.comp_apply]
    ring
  have hCube : Tendsto (fun i ↦ (q i)^3) l (𝓝 0) := by
    simpa only [zero_pow (show (3:ℕ) ≠ 0 by decide)] using (hq₀.pow 3)
  have hE : Tendsto E l (𝓝 0) := by
    simpa only [E,add_zero,mul_zero] using ((hMain.add hCube).const_mul (C*H))
  refine ⟨E,hE,?_⟩
  filter_upwards [hL.eventually hPar,hL.eventually_gt_atTop (0:ℝ),hLower,hβ,
    hq₀.eventually_le_const (show (0:ℝ) < 1 by norm_num),hE.eventually_le_const zero_lt_one]
    with i hPar hLi hqLo hβi hqHi hEi
  obtain ⟨n₀,τ,e,hn,hτ,he,hBound,hCost⟩ := hPar hqLo hqHi (by norm_num : (0:ℝ) ≤ 1)
    (show (1:ℝ) ≤ 1 from le_rfl) (show (0:ℝ) ≤ 0 from le_rfl) hH
  simp only [one_mul,zero_add] at hBound hCost
  have hβτ : β i*Real.sqrt τ ≤ K*Real.sqrt (τ/L i) := by
    have hEq : Real.sqrt (L i)*Real.sqrt (τ/L i) = Real.sqrt τ := by
      rw [← Real.sqrt_mul hLi.le,show L i*(τ/L i) = τ by field_simp [hLi.ne']]
    simpa only [mul_assoc,hEq] using mul_le_mul_of_nonneg_right hβi (Real.sqrt_nonneg (τ/L i))
  have hN : 0 ≤ n₀^4*(q i)^2 := by positivity
  have hBody :
      B*H*(Real.exp (-(γ*n₀))+n₀^4*(q i)^2*β i*Real.sqrt τ) ≤
        B*(1+K)*H*(Real.exp (-(γ*n₀))+n₀^4*(q i)^2*Real.sqrt (τ/L i)) := by
    have hBH : 0 ≤ B*H := by positivity
    have hExp : 0 ≤ Real.exp (-(γ*n₀)) := Real.exp_nonneg _
    have hSqrt : 0 ≤ n₀^4*(q i)^2*Real.sqrt (τ/L i) := mul_nonneg hN (Real.sqrt_nonneg _)
    have hβScale := mul_le_mul_of_nonneg_left hβτ hN
    rw [← mul_assoc] at hβScale
    calc
      _ ≤ B*H*(Real.exp (-(γ*n₀))+K*(n₀^4*(q i)^2*Real.sqrt (τ/L i))) := by
        apply mul_le_mul_of_nonneg_left (add_le_add_left _ _) hBH
        exact hβScale.trans_eq (by ring)
      _ = B*(1+K)*H*(Real.exp (-(γ*n₀))+n₀^4*(q i)^2*Real.sqrt (τ/L i)) -
          B*H*(K*Real.exp (-(γ*n₀))+n₀^4*(q i)^2*Real.sqrt (τ/L i)) := by ring
      _ ≤ _ := sub_le_self _ (mul_nonneg hBH (add_nonneg (mul_nonneg hK hExp) hSqrt))
  have hBody₀ : 0 ≤ B*(1+K)*H*
      (Real.exp (-(γ*n₀))+n₀^4*(q i)^2*Real.sqrt (τ/L i)) := by positivity
  have he₁ : e ≤ 1 := (le_add_of_nonneg_left hBody₀).trans (hBound.trans hEi)
  refine ⟨n₀,τ,hn,hτ,hBody.trans ((le_add_of_nonneg_right he.le).trans hBound),?_⟩
  have hNum : H*(2*D/H) = 2*D := by field_simp [hH.ne']
  rw [hNum] at hCost
  refine ((le_div_iff₀ he).2 ?_).trans hCost
  exact mul_le_of_le_one_right (by positivity) he₁

end FixedMass
