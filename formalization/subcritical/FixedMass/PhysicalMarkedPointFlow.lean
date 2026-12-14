import FixedMass.PhysicalMarkedFlowMoments
import FixedMass.PhysicalNonlinearPointResmoothing
import FixedMass.ScreeningRayleigh

/-! Literal pointwise moments of the mixed marked insertion when the
larger outer heat cutoff is comparable to the source cutoff. -/

open Filter Function MeasureTheory PAM4D Set TopologicalSpace
open scoped ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def physicalMarkedFlowOperator {Ω : Type*} [MeasurableSpace Ω] {m ρ : ℝ}
    (hm : 0 < m) (hρ : 0 < ρ) (U : ScreeningPotentialSection Ω) (ω : Ω) : UnitTorusOperator :=
  let K := cutoffGreen m (ρ^2) hm (pow_pos hρ 2)
  let V := effectivePotential K (U.operator ω)
  let J := effectiveMarked K (U.operator ω)
  J*cutoffHeatLog m hρ 0*V+V*cutoffHeatLog m hρ 0*J

theorem measurable_physicalMarkedFlowOperator_apply {Ω : Type*} [MeasurableSpace Ω] {m ρ : ℝ}
    (hm : 0 < m) (hρ : 0 < ρ) (U : ScreeningPotentialSection Ω) (f : UnitTorusL2) :
    Measurable (fun ω => physicalMarkedFlowOperator hm hρ U ω f) := by
  letI : SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
  let K := cutoffGreen m (ρ^2) hm (pow_pos hρ 2)
  let V := fun ω => effectivePotential K (U.operator ω)
  let J := fun ω => effectiveMarked K (U.operator ω)
  let L := cutoffHeatLog m hρ 0
  have hV (f : UnitTorusL2) : Measurable (fun ω => V ω f) :=
    (U.measurable_effectiveAction m (ρ^2) hm (pow_pos hρ 2) f).fst
  have hJ (f : UnitTorusL2) : Measurable (fun ω => J ω f) :=
    (U.measurable_effectiveAction m (ρ^2) hm (pow_pos hρ 2) f).snd.fst
  exact (measurable_operator_apply_random J hJ (L.measurable.comp (hV f))).add
    (measurable_operator_apply_random V hV (L.measurable.comp (hJ f)))

set_option maxRecDepth 3000 in
theorem physicalMarkedFlowKernel_eq_operator_of_gap {Ω : Type*} [MeasurableSpace Ω]
    {m δ ρ α : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hρ : 0 < ρ) (hα : 0 < α) (hα' : 2*α < 1)
    (U : ScreeningPotentialSection Ω) (ω : Ω)
    (hGap : physicalScreeningGapAt m hm hρ δ (U.operator ω)) (x y : UnitTorus) :
    let ht := mul_pos hα (sq_pos_of_pos hρ)
    let K := cutoffGreen m (ρ^2) hm (pow_pos hρ 2)
    physicalMarkedFlowKernel ht m ρ α (effectivePotential K (U.operator ω)) (effectiveMarked K (U.operator ω)) x y =
      (physicalHeatSmoothedKernel ht (physicalMarkedFlowOperator hm hρ U ω) (x,y)).re :=
  physicalMarkedFlowKernel_eq_operator hρ hρ hα (by linarith only [hα']) 0
    (by simp [cutoffTime]) _ _
    (physicalHeatSmoothedKernel_effectivePotential_real hm hδ hρ _ U ω hGap)
    (physicalHeatSmoothedKernel_effectiveMarked_real hm hδ hρ _ U ω hGap) x y

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 3000 in
theorem exists_integral_abs_physicalMarkedPointFlow_pow_le
    {m δ α c A z₁ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hα' : 2*α < 1)
    (hc : 0 < c) (hA : 1 ≤ A) (hz₁ : 0 < z₁) :
    ∃ B C : ℝ, 0 ≤ B ∧ 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ] {L ρ θ z₀ : ℝ} [Fact (0 < (1 : ℝ)/ρ)],
      0 < L → 0 ≤ z₀ → z₀ ≤ z₁ → ∀ (hρ : 0 < ρ), ρ ≤ 1/2 → 2*Real.pi*ρ ≤ 1 →
      4*(α*ρ^2) ≤ 1 → ∀ (hOut : α*ρ^2 ≤ θ) (U : ScreeningPotentialSection Ω),
      (∀ᵐ ω ∂μ, physicalScreeningGapAt m hm hρ δ (U.operator ω)) →
      let ht := mul_pos hα (sq_pos_of_pos hρ)
      let V := fun ω ↦ effectivePotential (cutoffGreen m (ρ^2) hm (pow_pos hρ 2)) (U.operator ω)
      (∀ (x : UnitTorus) (z : ℝ), z ∈ Icc z₀ z₁ → μ (physicalRoughKernelGood ht ρ z V x)ᶜ ≤
        ENNReal.ofReal (A*Real.exp (-(c*L*z^2)))) →
      ∀ (x y : UnitTorus) (p : ℕ), 0 < p →
      let hθ : 0 < θ := ht.trans_le hOut
      let F (ω : Ω) := ρ^4*(physicalHeatSmoothedKernel hθ (physicalMarkedFlowOperator hm hρ U ω) (x,y)).re
      Integrable (fun ω ↦ |F ω|^p) μ ∧ (∫ ω, |F ω|^p ∂μ) ≤ (B*(z₀+C*Real.sqrt p/Real.sqrt L))^p := by
  obtain ⟨B,C,hB,hC,hMom⟩ := exists_integral_physicalMarkedFlowEnvelope_pow_le hm hδ hα hα' hc hA hz₁
  refine ⟨B,C,hB,hC,?_⟩
  intro Ω _ μ _ L ρ θ z₀ _ hL hz₀ hzUpper hρ hHalf hπ hTime hOut U hGap ht V hTail x y p hp hθ F
  let D := physicalMarkedFlowOperator hm hρ U
  have hD (f : UnitTorusL2) : Measurable (fun ω => D ω f) := measurable_physicalMarkedFlowOperator_apply hm hρ U f
  let b := B*(z₀+C*Real.sqrt p/Real.sqrt L)
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hSub (x y : UnitTorus) : Integrable (fun ω => |ρ^4*(physicalHeatSmoothedKernel ht (D ω) (x,y)).re|^p) μ ∧
      (∫ ω, |ρ^4*(physicalHeatSmoothedKernel ht (D ω) (x,y)).re|^p ∂μ) ≤ b^p := by
    obtain ⟨hI,hM⟩ := hMom μ hL hz₀ hzUpper hρ hHalf hπ hTime U hGap hTail x y p
    let J := fun ω => effectiveMarked (cutoffGreen m (ρ^2) hm (pow_pos hρ 2)) (U.operator ω)
    let E (ω : Ω) := physicalMarkedFlowEnvelope ht m ρ α (V ω) (J ω) x y
    let G (ω : Ω) := ρ^4*(physicalHeatSmoothedKernel ht (D ω) (x,y)).re
    have hPair : Measurable (fun ω : Ω => ((x,y),ω)) := measurable_const.prodMk measurable_id
    have hG : Measurable G := (Complex.continuous_re.measurable.comp
      ((measurable_physicalHeatKernelField ht D hD).comp hPair)).const_mul _
    have hLe : ∀ᵐ ω ∂μ, |G ω|^p ≤ |E ω|^p := by
      filter_upwards [hGap] with ω hω
      let w := (1+dist x y/ρ)^16
      have hw : 1 ≤ w := one_le_pow₀ (le_add_of_nonneg_right (div_nonneg dist_nonneg hρ.le))
      have hEq : E ω = w*G ω := by
        dsimp only [E,physicalMarkedFlowEnvelope,G,w,D]
        rw [physicalMarkedFlowKernel_eq_operator_of_gap hm hδ hρ hα hα' U ω hω x y]
        ring
      rw [hEq,abs_mul w (G ω),abs_of_nonneg (zero_le_one.trans hw)]
      exact pow_le_pow_left₀ (abs_nonneg _) (le_mul_of_one_le_left (abs_nonneg _) hw) _
    have hIG : Integrable (fun ω => |G ω|^p) μ := hI.mono' (hG.abs.pow_const p).aestronglyMeasurable
      (hLe.mono fun ω hω => by rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)]; exact hω)
    exact ⟨hIG,(integral_mono_ae hIG hI hLe).trans hM⟩
  let s := θ-α*ρ^2
  have hs : 0 ≤ s := sub_nonneg.mpr hOut
  have hEq : s+α*ρ^2 = θ := sub_add_cancel _ _
  have h := integral_abs_physicalHeatSmoothedKernel_re_resmooth_pow_le hs ht D hD (ρ^4) x y hb hp hSub
  have hX : (fun ω => |ρ^4*(physicalHeatSmoothedKernel (add_pos_of_nonneg_of_pos hs ht) (D ω) (x,y)).re|^p) =
      fun ω => |F ω|^p := funext fun ω => congrArg (fun z : ℂ => |ρ^4*z.re|^p)
        (physicalHeatSmoothedKernel_congr_time (add_pos_of_nonneg_of_pos hs ht) hθ hEq (D ω) x y)
  rw [hX] at h
  exact h

end FixedMass
