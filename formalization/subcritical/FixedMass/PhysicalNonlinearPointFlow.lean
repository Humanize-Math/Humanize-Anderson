import FixedMass.PhysicalNonlinearPointResmoothing
import FixedMass.PhysicalNonlinearFlowMoments
import FixedMass.PhysicalNonlinearFrozenMoments

/-! Literal pointwise moments of the nonlinear insertion with a larger
outer heat cutoff. The constant stays uniform at equality of cutoffs. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 3000 in
theorem exists_integral_abs_physicalNonlinearPointFlow_pow_le
    {m δ α c A z₁ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hα' : 2*α < 1)
    (hc : 0 < c) (hA : 1 ≤ A) (hz₁ : 0 < z₁) :
    ∃ B C : ℝ, 0 ≤ B ∧ 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ] {L r₀ v θ z₀ : ℝ},
      0 < L → 0 ≤ z₀ → z₀ ≤ z₁ → ∀ (hr₀ : 0 < r₀),
      let ρ := r₀*Real.exp v
      let hρ := mul_pos hr₀ (Real.exp_pos v)
      [Fact (0 < (1 : ℝ)/ρ)] → ρ ≤ 1/2 → 2*Real.pi*ρ ≤ 1 →
      4*(α*ρ^2) ≤ 1 → ∀ (hOut : α*ρ^2 ≤ θ) (U : ScreeningPotentialSection Ω),
      (∀ᵐ ω ∂μ, physicalScreeningGapAt m hm hρ δ (U.operator ω)) →
      let ht := mul_pos hα (sq_pos_of_pos hρ)
      let V := fun ω ↦ effectivePotential (cutoffGreen m (ρ^2) hm (pow_pos hρ 2)) (U.operator ω)
      (∀ (x : UnitTorus) (z : ℝ), z ∈ Icc z₀ z₁ → μ (physicalRoughKernelGood ht ρ z V x)ᶜ ≤
        ENNReal.ofReal (A*Real.exp (-(c*L*z^2)))) →
      ∀ (x y : UnitTorus) (p : ℕ), 0 < p →
      let hθ : 0 < θ := ht.trans_le hOut
      let D (ω : Ω) := V ω*cutoffHeatLog m hr₀ v*V ω
      let X (ω : Ω) := ρ^6*(physicalHeatSmoothedKernel hθ (D ω) (x,y)).re
      Integrable (fun ω ↦ |X ω|^p) μ ∧ (∫ ω, |X ω|^p ∂μ) ≤ (B*(2*z₀^2+4*C^2*(p:ℝ)/L))^p := by
  obtain ⟨B,C,hB,hC,hMom⟩ := exists_integral_physicalNonlinearFlowEnvelope_pow_le hm hδ hα hα' hc hA hz₁
  refine ⟨B,C,hB,hC,?_⟩
  intro Ω _ μ _ L r₀ v θ z₀ hL hz₀ hzUpper hr₀ ρ hρ _ hHalf hπ hTime hOut U hGap ht V hTail x y p hp hθ D X
  have hV (f : UnitTorusL2) : Measurable (fun ω ↦ V ω f) :=
    (U.measurable_effectiveAction m (ρ^2) hm (pow_pos hρ 2) f).fst
  have hAction (f : UnitTorusL2) : Measurable (fun ω ↦ D ω f) :=
    measurable_operator_apply_random V hV ((cutoffHeatLog m hr₀ v).measurable.comp (hV f))
  let T := B*(2*z₀^2+4*C^2*(p:ℝ)/L)
  have hT : 0 ≤ T := by dsimp only [T]; positivity
  have hSub (x y : UnitTorus) :
      Integrable (fun ω ↦ |ρ^6*(physicalHeatSmoothedKernel ht (D ω) (x,y)).re|^p) μ ∧
        (∫ ω, |ρ^6*(physicalHeatSmoothedKernel ht (D ω) (x,y)).re|^p ∂μ) ≤ T^p := by
    obtain ⟨hIF,hF⟩ := hMom μ hL hz₀ hzUpper hρ hHalf hπ hTime U hGap hTail x y p
    let G (ω : Ω) := ρ^6*(physicalHeatSmoothedKernel ht (D ω) (x,y)).re
    let E (ω : Ω) := physicalNonlinearFlowEnvelope ht m ρ α (V ω) x y
    have hGm : Measurable G := (Complex.continuous_re.measurable.comp
      ((measurable_physicalHeatKernelField ht D hAction).comp
        (measurable_const.prodMk measurable_id))).const_mul _
    have hLt : α < 1/2 := by linarith only [hα']
    have hLe : ∀ᵐ ω ∂μ, |G ω|^p ≤ |E ω|^p := by
      filter_upwards [hGap] with ω hω
      have hR (a b : UnitTorus) := physicalHeatSmoothedKernel_effectivePotential_real hm hδ hρ ht U ω hω a b
      have hK := physicalNonlinearFlowKernel_eq_operator (m := m) hρ hr₀ hα hLt v (cutoffTime_eq_logRadius_sq r₀ v)
        (V ω) hR x y
      let w := (1+dist x y/ρ)^16
      have hw : 1 ≤ w := one_le_pow₀ (le_add_of_nonneg_right (div_nonneg dist_nonneg hρ.le))
      have hE : E ω = w*G ω := by
        dsimp only [E,physicalNonlinearFlowEnvelope,G,w,D]
        rw [hK]
        ring
      rw [hE,abs_mul w (G ω),abs_of_nonneg (zero_le_one.trans hw)]
      exact pow_le_pow_left₀ (abs_nonneg _) (le_mul_of_one_le_left (abs_nonneg _) hw) _
    have hIF' : Integrable (fun ω ↦ |E ω|^p) μ := hIF
    have hIG : Integrable (fun ω ↦ |G ω|^p) μ :=
      hIF'.mono' (hGm.abs.pow_const p).aestronglyMeasurable
        (hLe.mono (fun ω hw ↦ by
        rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (abs_nonneg (G ω)) p)]
        exact hw))
    exact ⟨hIG,(integral_mono_ae hIG hIF hLe).trans hF⟩
  let s := θ-α*ρ^2
  have hs : 0 ≤ s := sub_nonneg.mpr hOut
  have hEq : s+α*ρ^2 = θ := sub_add_cancel _ _
  have hSm := integral_abs_physicalHeatSmoothedKernel_re_resmooth_pow_le hs ht D hAction (ρ^6) x y hT hp hSub
  have hKernel (ω : Ω) : physicalHeatSmoothedKernel (add_pos_of_nonneg_of_pos hs ht) (D ω) (x,y) =
      physicalHeatSmoothedKernel hθ (D ω) (x,y) :=
    physicalHeatSmoothedKernel_congr_time (add_pos_of_nonneg_of_pos hs ht) hθ hEq (D ω) x y
  have hXs : (fun ω ↦ |ρ^6*(physicalHeatSmoothedKernel (add_pos_of_nonneg_of_pos hs ht) (D ω) (x,y)).re|^p) =
      fun ω ↦ |X ω|^p := funext (fun ω ↦ congrArg (fun z : ℂ ↦ |ρ^6*z.re|^p) (hKernel ω))
  rw [hXs] at hSm
  exact hSm

end FixedMass
