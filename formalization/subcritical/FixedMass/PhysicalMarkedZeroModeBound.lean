import FixedMass.PhysicalHeatCumulantMass
import FixedMass.PhysicalHeatKernelSpatialDecay
import FixedMass.PhysicalMarkedMiddleChain
import FixedMass.OrdinaryCumulantFlow

/-! Uniform zeroth Fourier coefficient of the genuine marked kernel. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass InnerProductSpace

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2600000 in
theorem exists_norm_physicalMarkedZeroMode_le {m δ α : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω]
      {r : ℝ} (hr : 0 < r), r ≤ 1 → 2*Real.pi*r ≤ 1 → 4*(α*r^2) ≤ 1 →
      ∀ (U : ScreeningPotentialSection Ω) (ω : Ω),
      physicalScreeningGapAt m hm hr δ (U.operator ω) →
      let K := cutoffGreen m (r^2) hm (pow_pos hr 2)
      let e := torusOperatorMode 1 (0 : Grid 4)
      ‖kernelPair (effectiveMarked K (U.operator ω)) e e‖ ≤ C := by
  obtain ⟨B,γ,hB,hγ,hDecay⟩ := exists_physicalHeatSmoothedMarkedKernel_exponential_decay hm hδ hα
  obtain ⟨D,hD,hMass⟩ := exists_unitTorus_integral_exp_distance_le_all_scales hγ
  refine ⟨B*D,mul_nonneg hB hD,?_⟩
  intro Ω _ r hr hr₁ hπ hTime U ω hGap K e
  let t := mul_pos hα (sq_pos_of_pos hr)
  let J := effectiveMarked K (U.operator ω)
  let μ : Measure (UnitTorus × UnitTorus) := (volume : Measure UnitTorus).prod volume
  let f (z : UnitTorus × UnitTorus) := physicalHeatSmoothedKernel t J z
  let w (z : UnitTorus × UnitTorus) := Real.exp (-γ*(dist z.1 z.2/r))
  have hf : Integrable f μ := (continuous_physicalHeatSmoothedKernel t J).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hwC : Continuous w := by unfold w; fun_prop
  have hw : Integrable w μ := hwC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hWI : (∫ z,w z ∂μ) ≤ D*r^4 := by
    rw [integral_prod _ hw]
    have h := integral_mono hw.integral_prod_left (integrable_const (D*r^4)) (fun x => hMass hr x)
    have hVol : (volume : Measure UnitTorus) univ = 1 := by rw [torusVolume4]; norm_num
    simpa only [integral_const,Measure.real,hVol,ENNReal.toReal_one,one_smul] using h
  have hPair : (∫ z,f z ∂μ) = kernelPair J e e := integral_physicalHeatSmoothedKernel_eq_constant t J
  rw [← hPair]
  calc
    _ ≤ ∫ z,‖f z‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ z,(B*r⁻¹^4)*w z ∂μ := integral_mono hf.norm (hw.const_mul _)
      (fun z => hDecay hr hr₁ hπ hTime U ω hGap z.1 z.2)
    _ = (B*r⁻¹^4)*(∫ z,w z ∂μ) := integral_const_mul _ _
    _ ≤ (B*r⁻¹^4)*(D*r^4) := mul_le_mul_of_nonneg_left hWI (by positivity)
    _ = _ := by field_simp [hr.ne'] <;> ring

set_option maxHeartbeats 1600000 in
theorem exists_norm_integral_physicalMarkedZeroMode_le {m δ α : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] {r : ℝ} (hr : 0 < r),
      r ≤ 1 → 2*Real.pi*r ≤ 1 → 4*(α*r^2) ≤ 1 →
      ∀ (U : ScreeningPotentialSection Ω), (∀ᵐ ω ∂P, physicalScreeningGapAt m hm hr δ (U.operator ω)) →
      let K := cutoffGreen m (r^2) hm (pow_pos hr 2)
      let e := torusOperatorMode 1 (0 : Grid 4)
      let F (ω : Ω) := kernelPair (effectiveMarked K (U.operator ω)) e e
      Integrable F P ∧ ‖∫ ω,F ω ∂P‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := exists_norm_physicalMarkedZeroMode_le hm hδ hα
  refine ⟨C,hC,?_⟩
  intro Ω _ P _ r hr hr₁ hπ hTime U hGap K e F
  have hF : Measurable F := measurable_kernelPair
    (fun f => (U.measurable_effectiveAction m (r^2) hm (pow_pos hr 2) f).snd.fst) e e
  have hB : ∀ᵐ ω ∂P, ‖F ω‖ ≤ C := hGap.mono fun ω hω => h hr hr₁ hπ hTime U ω hω
  exact ⟨(integrable_const C).mono' hF.aestronglyMeasurable hB,
    by simpa only [measureReal_univ_eq_one,mul_one] using (norm_integral_le_of_norm_le_const hB)⟩

end FixedMass
