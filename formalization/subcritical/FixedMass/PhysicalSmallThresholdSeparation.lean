import FixedMass.PhysicalHeatKernelSpatialDecay
import FixedMass.NonlinearRelativeRemainderLimit

/-! A weighted rough-kernel threshold can only be exceeded at a separation
of order one plus the logarithm of the inverse threshold. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass Topology

noncomputable section
namespace FixedMass

theorem exists_polynomial_exponential_separation_cutoff
    {C γ : ℝ} (hC : 0 ≤ C) (hγ : 0 < γ) (k : ℕ) :
    ∃ B > 0, ∀ {d z : ℝ}, 0 < z → z ≤ 1 → B*(1+|Real.log z|) ≤ d →
      (1+d)^k*C*Real.exp (-γ*d) ≤ z/2 := by
  have hL : Tendsto (fun d : ℝ ↦ (C*2^k)*(d^k*Real.exp (-(γ/2)*d))) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast,neg_mul] using
      polynomial_exponential_budget (half_pos hγ) (k:ℝ) (C*2^k)
  obtain ⟨T,hT⟩ := eventually_atTop.1 (hL.eventually (Iio_mem_nhds (show (0:ℝ) < 1/2 by norm_num)))
  let B := max T (max 1 (2/γ))
  have hB : 0 < B := zero_lt_one.trans_le ((le_max_left 1 (2/γ)).trans (le_max_right T _))
  refine ⟨B,hB,?_⟩
  intro d z hz hz₁ hd
  have hWB : B ≤ B*(1+|Real.log z|) :=
    le_mul_of_one_le_right hB.le (by linarith only [abs_nonneg (Real.log z)])
  have hd₁ : 1 ≤ d := (le_max_left 1 (2/γ)).trans ((le_max_right T _).trans (hWB.trans hd))
  have hdT : T ≤ d := (le_max_left _ _).trans (hWB.trans hd)
  have hLog : Real.exp (-(γ/2)*d) ≤ z := by
    rw [← Real.exp_log hz]
    apply Real.exp_le_exp.mpr
    have hB' : 2/γ ≤ B := (le_max_right 1 _).trans (le_max_right T _)
    have hBig := (mul_le_mul_of_nonneg_right hB' (show 0 ≤ 1+|Real.log z| by positivity)).trans hd
    have hBig' := mul_le_mul_of_nonneg_left hBig (half_pos hγ).le
    rw [← mul_assoc,show γ/2*(2/γ) = 1 by field_simp [hγ.ne'],one_mul] at hBig'
    have hNeg := Real.log_nonpos hz.le hz₁
    rw [abs_of_nonpos hNeg] at hBig'
    linarith only [hBig']
  have hPow : (1+d)^k ≤ (2*d)^k :=
    pow_le_pow_left₀ (by linarith only [hd₁]) (by linarith only [hd₁]) _
  calc
    _ ≤ (2*d)^k*C*Real.exp (-γ*d) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPow hC) (Real.exp_nonneg _)
    _ = ((C*2^k)*(d^k*Real.exp (-(γ/2)*d)))*Real.exp (-(γ/2)*d) := by
      rw [mul_pow,show ((C*2^k)*(d^k*Real.exp (-(γ/2)*d)))*Real.exp (-(γ/2)*d) =
        (C*2^k*d^k)*(Real.exp (-(γ/2)*d)*Real.exp (-(γ/2)*d)) by ring,
        ← Real.exp_add,show -(γ/2)*d+(-(γ/2)*d) = -γ*d by ring]
      ring
    _ ≤ (1/2 : ℝ)*z := mul_le_mul (hT d hdT).le hLog (Real.exp_nonneg _) (by norm_num)
    _ = _ := by ring

theorem exists_physical_smallThreshold_weighted_point_le_far
    {m δ α : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) :
    ∃ B > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] {r : ℝ} (hr : 0 < r),
      r ≤ 1 → 2*Real.pi*r ≤ 1 → 4*(α*r^2) ≤ 1 →
      ∀ (U : ScreeningPotentialSection Ω) (ω : Ω),
      physicalScreeningGapAt m hm hr δ (U.operator ω) →
      ∀ (x y : UnitTorus) {z : ℝ}, 0 < z → z ≤ 1 →
      B*(1+|Real.log z|) ≤ dist x y/r →
      let K := cutoffGreen m (r^2) hm (pow_pos hr 2)
      let ht := mul_pos hα (sq_pos_of_pos hr)
      (1+dist x y/r)^16*r^6*‖physicalHeatSmoothedKernel ht (effectivePotential K (U.operator ω)) (x,y)‖ ≤ z/2 := by
  obtain ⟨C,γ,hC,hγ,hDecay⟩ := exists_physicalHeatSmoothedKernel_exponential_decay hm hδ hα
  obtain ⟨B,hB,hCut⟩ := exists_polynomial_exponential_separation_cutoff hC hγ 16
  refine ⟨B,hB,?_⟩
  intro Ω _ r hr hr₁ hπ hTime U ω hGap x y z hz hz₁ hzFar K ht
  let d := dist x y/r
  have hD : 0 ≤ d := div_nonneg dist_nonneg hr.le
  have h := hDecay hr hr₁ hπ hTime U ω hGap x y
  change ‖physicalHeatSmoothedKernel ht (effectivePotential K (U.operator ω)) (x,y)‖ ≤ C*r⁻¹^6*Real.exp (-γ*d) at h
  calc
    _ ≤ (1+d)^16*r^6*(C*r⁻¹^6*Real.exp (-γ*d)) :=
      mul_le_mul_of_nonneg_left h (mul_nonneg (pow_nonneg (by positivity) _) (pow_nonneg hr.le _))
    _ = (1+d)^16*C*Real.exp (-γ*d) := by
      rw [show (1+d)^16*r^6*(C*r⁻¹^6*Real.exp (-γ*d)) =
        (r^6*r⁻¹^6)*((1+d)^16*C*Real.exp (-γ*d)) by ring,
        ← mul_pow,mul_inv_cancel₀ hr.ne',one_pow,one_mul]
    _ ≤ z/2 := hCut hz hz₁ hzFar

end FixedMass
