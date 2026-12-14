import FixedMass.PhysicalNonlinearPointFlow
import FixedMass.PhysicalFrozenFlowIntegral
import FixedMass.NonlinearTimeIntegratedUniformMoments
import FixedMass.NonlinearDirectMomentTail

/-! At the terminal comparable radii, use the actual heat-smoothed
pointwise insertion and integrate its moments in logarithmic time. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Interval

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def physicalNormalizedPointFlow {Ω : Type*} [MeasurableSpace Ω] {m r₀ θ : ℝ}
    (hm : 0 < m) (hr₀ : 0 < r₀) (hθ : 0 < θ) (U : ScreeningPotentialSection Ω)
    (R : ℝ) (x y : UnitTorus) (ω : Ω) (v : ℝ) : ℝ :=
  let V := ordinaryEffectivePath hm r₀ U.operator v ω
  R^6*(physicalHeatSmoothedKernel hθ (V*cutoffHeatLog m hr₀ v*V) (x,y)).re

set_option maxHeartbeats 1300000 in
theorem measurable_physicalNormalizedPointFlow {Ω : Type*} [MeasurableSpace Ω] {m r₀ θ : ℝ}
    (hm : 0 < m) (hr₀ : 0 < r₀) (hθ : 0 < θ) (U : ScreeningPotentialSection Ω)
    (R : ℝ) (x y : UnitTorus) : Measurable (uncurry (physicalNormalizedPointFlow hm hr₀ hθ U R x y)) := by
  let V (p : ℝ × Ω) := ordinaryEffectivePath hm r₀ U.operator p.1 p.2
  have hVm (f : UnitTorusL2) : Measurable (fun p ↦ V p f) :=
    measurable_ordinaryEffectivePath_apply_parameter hm hr₀ U.bound_nonneg U.operator U.operator_norm_le U.operator_measurable f
  have hK : Continuous (cutoffHeatLog m hr₀) := continuous_iff_continuousAt.2 fun v ↦
    (continuousOn_cutoffHeatLog (a := v-1) (b := v+1) hm hr₀).continuousAt
      (Icc_mem_nhds (by linarith : v-1 < v) (by linarith : v < v+1))
  let C (p : ℝ × Ω) := cutoffHeatLog m hr₀ p.1
  have hC (f : UnitTorusL2) : Measurable (fun p ↦ C p f) :=
    (hK.measurable.comp measurable_fst).apply_continuousLinearMap f
  let D (p : ℝ × Ω) := V p*C p*V p
  have hD (f : UnitTorusL2) : Measurable (fun p ↦ D p f) :=
    measurable_operator_apply_random V hVm (measurable_operator_apply_random C hC (hVm f))
  let K (p : ℝ × Ω) := physicalHeatSmoothedKernel hθ (D p) (x,y)
  have hM : Measurable K := measurable_kernelPair (A := D) hD
    (physicalHeatVector hθ x) (physicalHeatVector hθ y)
  let F (p : ℝ × Ω) := R^6*(K p).re
  have hF : Measurable F := (Complex.continuous_re.measurable.comp hM).const_mul _
  change Measurable (F ∘ (Prod.swap : Ω × ℝ → ℝ × Ω))
  exact hF.comp measurable_swap

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 3000 in
theorem exists_integral_abs_physicalNormalizedPointFlow_interval_pow_le
    {m δ α c A z₁ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hα' : 2*α < 1)
    (hc : 0 < c) (hA : 1 ≤ A) (hz₁ : 0 < z₁) :
    ∃ B C : ℝ, 0 ≤ B ∧ 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ] {L r₀ R θ z₀ a b : ℝ},
      0 < L → 0 ≤ z₀ → z₀ ≤ z₁ → ∀ (hr₀ : 0 < r₀) (hθ : 0 < θ), 0 < R →
      a ≤ b → b-a ≤ 1 → ∀ (U : ScreeningPotentialSection Ω),
      (∀ s ∈ Ioc a b, let ρ := r₀*Real.exp s;
        R/2 ≤ ρ ∧ ρ ≤ 1/2 ∧ 2*Real.pi*ρ ≤ 1 ∧ 4*(α*ρ^2) ≤ 1 ∧ α*ρ^2 ≤ θ) →
      (∀ s ∈ Ioc a b, ∀ᵐ ω ∂μ, physicalScreeningGapAt m hm (mul_pos hr₀ (Real.exp_pos s)) δ (U.operator ω)) →
      (∀ s ∈ Ioc a b, ∀ (x : UnitTorus) (z : ℝ), z ∈ Icc z₀ z₁ →
        μ (physicalRoughKernelGood (mul_pos hα (sq_pos_of_pos (mul_pos hr₀ (Real.exp_pos s))))
          (r₀*Real.exp s) z (ordinaryEffectivePath hm r₀ U.operator s) x)ᶜ ≤
            ENNReal.ofReal (A*Real.exp (-(c*L*z^2)))) →
      ∀ (x y : UnitTorus) (p : ℕ), 0 < p →
      let X (ω : Ω) := ∫ s in a..b, physicalNormalizedPointFlow hm hr₀ hθ U R x y ω s
      Integrable (fun ω ↦ |X ω|^p) μ ∧ (∫ ω, |X ω|^p ∂μ) ≤ (B*(2*z₀^2+4*C^2*(p:ℝ)/L))^p := by
  obtain ⟨B,C,hB,hC,hMom⟩ := exists_integral_abs_physicalNonlinearPointFlow_pow_le hm hδ hα hα' hc hA hz₁
  refine ⟨64*B,C,by positivity,hC,?_⟩
  intro Ω _ μ _ L r₀ R θ z₀ a b hL hz₀ hzUpper hr₀ hθ hR hab hAb U hRadius hGap hTail x y p hp X
  let F := physicalNormalizedPointFlow hm hr₀ hθ U R x y
  let T := 64*B*(2*z₀^2+4*C^2*(p:ℝ)/L)
  have hT : 0 ≤ T := by dsimp only [T]; positivity
  have hPoint (s : ℝ) (hs : s ∈ Ioc a b) :
      Integrable (fun ω ↦ |F ω s|^p) μ ∧ (∫ ω, |F ω s|^p ∂μ) ≤ T^p := by
    let ρ := r₀*Real.exp s
    have hρ : 0 < ρ := mul_pos hr₀ (Real.exp_pos _)
    letI : Fact (0 < (1:ℝ)/ρ) := ⟨div_pos zero_lt_one hρ⟩
    obtain ⟨hρR,hρHalf,hρπ,hρTime,hOut⟩ := hRadius s hs
    have hE := ordinaryEffectivePath_eq_at_logRadius hm hr₀ U.operator s
    have hT' (x : UnitTorus) (z : ℝ) (hz : z ∈ Icc z₀ z₁) :
        μ (physicalRoughKernelGood (mul_pos hα (sq_pos_of_pos hρ)) ρ z
          (fun ω ↦ effectivePotential (cutoffGreen m (ρ^2) hm (pow_pos hρ 2)) (U.operator ω)) x)ᶜ ≤
            ENNReal.ofReal (A*Real.exp (-(c*L*z^2))) := by
      simpa only [hE] using hTail s hs x z hz
    obtain ⟨hM,hMLe⟩ := hMom μ hL hz₀ hzUpper hr₀ hρHalf hρπ hρTime hOut U (hGap s hs) hT' x y p hp
    let G (ω : Ω) := physicalNormalizedPointFlow hm hr₀ hθ U ρ x y ω s
    have hRewrite (S : ℝ) (ω : Ω) : physicalNormalizedPointFlow hm hr₀ hθ U S x y ω s =
        S^6*(physicalHeatSmoothedKernel hθ
          (effectivePotential (cutoffGreen m (ρ^2) hm (pow_pos hρ 2)) (U.operator ω)*
            cutoffHeatLog m hr₀ s*effectivePotential (cutoffGreen m (ρ^2) hm (pow_pos hρ 2)) (U.operator ω)) (x,y)).re := by
      unfold physicalNormalizedPointFlow
      rw [hE]
    have hI : Integrable (fun ω ↦ |G ω|^p) μ := by
      simpa only [G,hRewrite] using hM
    have hLe : (∫ ω, |G ω|^p ∂μ) ≤ (B*(2*z₀^2+4*C^2*(p:ℝ)/L))^p := by
      simpa only [G,hRewrite] using hMLe
    let k := (R/ρ)^6
    have hk : 0 ≤ k := by dsimp only [k]; positivity
    have hK : k ≤ 64 := by
      change R/2 ≤ ρ at hρR
      have h := (div_le_iff₀ hρ).2 (by linarith only [hρR] : R ≤ 2*ρ)
      have hP : (R/ρ)^6 ≤ (2:ℝ)^6 := pow_le_pow_left₀ (div_nonneg hR.le hρ.le) h 6
      norm_num only [show (2:ℝ)^6 = 64 by norm_num] at hP
      exact hP
    have hScale (ω : Ω) : F ω s = k*G ω := by
      change physicalNormalizedPointFlow hm hr₀ hθ U R x y ω s =
        (R/ρ)^6*physicalNormalizedPointFlow hm hr₀ hθ U ρ x y ω s
      rw [hRewrite,hRewrite,div_pow]
      field_simp [hρ.ne'] <;> ring
    simp_rw [hScale,abs_mul,abs_of_nonneg hk,mul_pow]
    refine ⟨hI.const_mul _,?_⟩
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left hLe (pow_nonneg hk _)).trans ?_
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    exact (mul_le_mul_of_nonneg_right hK (show 0 ≤ B*(2*z₀^2+4*C^2*(p:ℝ)/L) by positivity)).trans_eq (by dsimp only [T]; ring)
  obtain ⟨hI,hLe⟩ := integral_abs_nonlinearTimeIntegrated_pow_le_of_uniform_moments μ F
    (measurable_physicalNormalizedPointFlow hm hr₀ hθ U R x y) hT hab hp hPoint
  exact ⟨hI,hLe.trans (pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hab) hT)
    (mul_le_of_le_one_left hT hAb) _)⟩

end FixedMass
