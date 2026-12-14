import FixedMass.PhysicalHeatKernelSpatialDecay
import FixedMass.PhysicalExponentialTailIntegral

/-! Literal spatial truncation of the smoothed effective kernel.
Integrating over the second spatial variable costs four powers of
the current scale. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private abbrev unitHaar : Measure UnitTorus := volume

set_option maxHeartbeats 1300000

def physicalFullKernelCellPairing {Ω : Type*} {t : ℝ} (ht : 0 < t)
    (V : Ω → UnitTorusOperator) (ψ : C(UnitTorus × UnitTorus, ℝ)) (S : Set UnitTorus)
    (ω : Ω) : ℝ :=
  ∫ p in S ×ˢ univ, ψ p * (physicalHeatSmoothedKernel ht (V ω) p).re ∂unitHaar.prod unitHaar

private theorem lintegral_exp_distance_fiber {β r b : ℝ} {S : Set UnitTorus}
    (hD : MeasurableSet {p : UnitTorus × UnitTorus | b*r < dist p.1 p.2}) :
    (∫⁻ p in {p : UnitTorus × UnitTorus | b*r < dist p.1 p.2},
      ENNReal.ofReal (Real.exp (-β*(dist p.1 p.2/r))) ∂(unitHaar.restrict S).prod unitHaar) =
    ∫⁻ x, (∫⁻ y in (Metric.closedBall x (b*r))ᶜ,
      ENNReal.ofReal (Real.exp (-β*(dist x y/r))) ∂unitHaar) ∂unitHaar.restrict S := by
  let D := {p : UnitTorus × UnitTorus | b*r < dist p.1 p.2}
  let f (p : UnitTorus × UnitTorus) := ENNReal.ofReal (Real.exp (-β*(dist p.1 p.2/r)))
  have hf : Measurable f := ENNReal.continuous_ofReal.measurable.comp
    (Real.continuous_exp.comp (continuous_const.mul (continuous_dist.div_const r))).measurable
  rw [← lintegral_indicator hD, lintegral_prod _ (hf.indicator hD).aemeasurable]
  apply lintegral_congr
  intro x
  rw [← lintegral_indicator (Metric.isClosed_closedBall.measurableSet.compl :
    MeasurableSet (Metric.closedBall x (b*r))ᶜ)]
  apply lintegral_congr
  intro y
  have hMem : (x,y) ∈ D ↔ y ∈ (Metric.closedBall x (b*r))ᶜ := by
    simp only [D,mem_setOf_eq,mem_compl_iff,Metric.mem_closedBall,not_le,dist_comm]
  by_cases hy : y ∈ (Metric.closedBall x (b*r))ᶜ
  · rw [indicator_of_mem hy,indicator_of_mem (hMem.mpr hy)]
  · rw [indicator_of_not_mem hy,indicator_of_not_mem (fun h ↦ hy (hMem.mp h))]

theorem exists_physicalFullKernelCellPairing_sub_truncated_le_of_subset {m δ α : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) :
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∀ {Ω : Type*} [MeasurableSpace Ω]
      {r : ℝ} (hr : 0 < r), r ≤ 1 → 2 * Real.pi * r ≤ 1 → 4 * (α * r ^ 2) ≤ 1 →
      ∀ (U : ScreeningPotentialSection Ω) (ω : Ω),
      physicalScreeningGapAt m hm hr δ (U.operator ω) →
      ∀ (ψ : C(UnitTorus × UnitTorus, ℝ)) (z : UnitTorus) (b : ℝ) (S : Set UnitTorus),
      MeasurableSet S → S ⊆ Metric.closedBall z (r/2) → ∀ {w : ℝ}, 0 ≤ w →
      (∀ p : UnitTorus × UnitTorus, p.1 ∈ S → ‖ψ p‖ ≤ w) →
      let K := cutoffGreen m (r ^ 2) hm (pow_pos hr 2)
      let ht := mul_pos hα (sq_pos_of_pos hr)
      let V := fun p ↦ effectivePotential K (U.operator p)
      |physicalFullKernelCellPairing ht V ψ S ω -
        physicalKernelCellPairing ht V ψ S (b*r) ω| ≤
        w * C * r^2 * Real.exp (-γ*b) := by
  obtain ⟨A,β,hA,hβ,hDecay⟩ := exists_physicalHeatSmoothedKernel_exponential_decay hm hδ hα
  obtain ⟨D,hD,hIntegral⟩ := exists_unitHaar_lintegral_exp_distance_tail_le hβ
  refine ⟨A*D,β/2,mul_nonneg hA hD,half_pos hβ,?_⟩
  intro Ω _ r hr hr₁ hπr hTime U ω hGap ψ z b S hS hSub w hw hψ K ht V
  let E := {p : UnitTorus × UnitTorus | b*r < dist p.1 p.2}
  let μ := (unitHaar.restrict S).prod unitHaar
  have hE : MeasurableSet E := measurableSet_lt measurable_const continuous_dist.measurable
  let f (p : UnitTorus × UnitTorus) := ψ p * (physicalHeatSmoothedKernel ht (V ω) p).re
  have hfm : Continuous f := ψ.continuous.mul
    (Complex.continuous_re.comp (continuous_physicalHeatSmoothedKernel ht (V ω)))
  have hInt : Integrable f μ :=
    hfm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hCrop : μ.restrict Eᶜ = (unitHaar.prod unitHaar).restrict (physicalKernelCellRegion S (b*r)) := by
    dsimp only [μ]
    rw [Measure.restrict_prod_eq_prod_univ, Measure.restrict_restrict hE.compl]
    congr 1
    ext p
    simp [E,physicalKernelCellRegion, and_comm, dist_comm]
  have hSplit : physicalFullKernelCellPairing ht V ψ S ω -
      physicalKernelCellPairing ht V ψ S (b*r) ω = ∫ p in E, f p ∂μ := by
    change (∫ p, f p ∂((unitHaar.prod unitHaar).restrict (S ×ˢ univ))) -
      (∫ p, f p ∂((unitHaar.prod unitHaar).restrict (physicalKernelCellRegion S (b*r)))) = _
    rw [← Measure.restrict_prod_eq_prod_univ,← hCrop]
    change (∫ p, f p ∂μ) - (∫ p in Eᶜ, f p ∂μ) = _
    rw [← integral_add_compl hE hInt,add_sub_cancel_right]
  have hCellVol : unitHaar S ≤ ENNReal.ofReal (r^4) := by
    apply (measure_mono hSub).trans
    simpa only [show 2*(r/2) = r by ring] using
      unitTorus_volume_closedBall_le z (show 0 ≤ r/2 by positivity)
  have hTailExp : (∫⁻ p in E, ENNReal.ofReal (Real.exp (-β*(dist p.1 p.2/r))) ∂μ) ≤
      ENNReal.ofReal (D*r^8*Real.exp (-(β/2)*b)) := by
    rw [lintegral_exp_distance_fiber hE]
    refine (lintegral_mono (fun x ↦ hIntegral hr x b)).trans ?_
    rw [lintegral_const, Measure.restrict_apply_univ]
    refine (mul_le_mul_of_nonneg_left hCellVol (zero_le _)).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have hSupport : ∀ᵐ p ∂μ.restrict E, p.1 ∈ S := by
    exact ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (μ := unitHaar) hS))
  let g (p : UnitTorus × UnitTorus) := ENNReal.ofReal (Real.exp (-β*(dist p.1 p.2/r)))
  have hg : Measurable g := ENNReal.continuous_ofReal.measurable.comp
    (Real.continuous_exp.comp (continuous_const.mul (continuous_dist.div_const r))).measurable
  have hPoint : ∀ᵐ p ∂μ.restrict E, ENNReal.ofReal ‖f p‖ ≤
      ENNReal.ofReal (w*A*r⁻¹^6) * g p := by
    filter_upwards [hSupport] with p hp
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [show ‖f p‖ = ‖ψ p‖ * ‖(physicalHeatSmoothedKernel ht (V ω) p).re‖ by simp [f,norm_mul]]
    exact (mul_le_mul (hψ p hp)
      ((Complex.abs_re_le_norm _).trans (hDecay hr hr₁ hπr hTime U ω hGap p.1 p.2))
      (abs_nonneg _) hw).trans_eq (by ring)
  rw [hSplit,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm f).trans ?_
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [ofReal_integral_eq_lintegral_ofReal hInt.integrableOn.norm
    (Eventually.of_forall fun p ↦ norm_nonneg (f p))]
  refine (lintegral_mono_ae hPoint).trans ?_
  rw [lintegral_const_mul _ hg]
  refine (mul_le_mul_of_nonneg_left hTailExp (zero_le _)).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp [hr.ne']
  <;> ring

theorem exists_physicalFullKernelCellPairing_sub_truncated_le {m δ α : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) :
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∀ {Ω : Type*} [MeasurableSpace Ω]
      {r : ℝ} (hr : 0 < r), r ≤ 1 → 2 * Real.pi * r ≤ 1 → 4 * (α * r ^ 2) ≤ 1 →
      ∀ (U : ScreeningPotentialSection Ω) (ω : Ω),
      physicalScreeningGapAt m hm hr δ (U.operator ω) →
      ∀ (ψ : C(UnitTorus × UnitTorus, ℝ)) (z : UnitTorus) (b : ℝ) {w : ℝ}, 0 ≤ w →
      (∀ p : UnitTorus × UnitTorus, p.1 ∈ Metric.closedBall z (r/2) → ‖ψ p‖ ≤ w) →
      let S := Metric.closedBall z (r/2)
      let K := cutoffGreen m (r ^ 2) hm (pow_pos hr 2)
      let ht := mul_pos hα (sq_pos_of_pos hr)
      let V := fun p ↦ effectivePotential K (U.operator p)
      |physicalFullKernelCellPairing ht V ψ S ω -
        physicalKernelCellPairing ht V ψ S (b*r) ω| ≤
        w * C * r^2 * Real.exp (-γ*b) := by
  obtain ⟨C,γ,hC,hγ,h⟩ := exists_physicalFullKernelCellPairing_sub_truncated_le_of_subset hm hδ hα
  refine ⟨C,γ,hC,hγ,?_⟩
  intro Ω _ r hr hr₁ hπr hTime U ω hGap ψ z b w hw hψ
  exact h hr hr₁ hπr hTime U ω hGap ψ z b _ Metric.isClosed_closedBall.measurableSet
    (fun _ hx ↦ hx) hw hψ

end FixedMass
