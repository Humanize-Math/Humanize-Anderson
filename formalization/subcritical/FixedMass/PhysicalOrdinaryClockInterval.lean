import FixedMass.PhysicalCumulantClock
import FixedMass.PhysicalScreeningFlowGap

/-! Integrated ordinary cumulant bounds on a screened interval in the
logarithmic clock, using the final heat time throughout the interval. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Classical InnerProductSpace

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000 in
theorem exists_physicalOrdinary_clockInterval_bound {α : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1/4)
    (k : ℕ) (e : Fin k × Bool ≃ Fin ((2*k-1)+1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {m r₀ a b T c : ℝ} (hm : 0 < m) (hr : 0 < r₀) (hab : a ≤ b) (hbT : b ≤ T) (hc : 0 < c)
      (U : ScreeningPotentialSection Ω),
      let r (s : ℝ) := Real.exp s*r₀
      let ht (s : ℝ) := mul_pos hα (sq_pos_of_pos (mul_pos (Real.exp_pos s) hr))
      let V := ordinaryEffectivePath hm r₀ U.operator
      let F (s : ℝ) := physicalHeatCumulant P (ht T) (fun _ : Fin k ↦ V s)
      let q (s : ℝ) := physicalArityProfile P (ht s) (V s) (r s) 8
      let source (s : ℝ) := ∑ i : Fin k, ordinaryHierarchySlotSource i (q s)
      r T ≤ 1 →
      (∀ s ∈ Icc a b, ∀ ω (f : UnitTorusDomain), c * ‖(f : UnitTorusL2)‖^2 ≤
        (⟪(f : UnitTorusL2), screenedOperator m (cutoffTime r₀ s) hm (cutoffTime_pos hr s)
          (U.operator ω) f⟫_ℂ).re) →
      (∀ s ∈ Icc a b, ∀ {J : Type} [Fintype J] a x,
        physicalHeatCumulant P (ht s) (fun _ : J ↦ V s) ((a+·) ∘ x) =
          physicalHeatCumulant P (ht s) (fun _ : J ↦ V s) x) →
      (∀ s ∈ Icc a b, ∀ i : Fin k, ∀ {t : ℝ} (hu : 0 < t) a x,
        let G := ordinaryGeneratorSlots (V s) (cutoffHeatLog m hr s) i
        physicalHeatCumulant P hu G ((a+·) ∘ x) = physicalHeatCumulant P hu G x) →
      aritySpatialScale (r T) k * endpointAnchoredNorm (r T) 8 (F b) ≤
        aritySpatialScale (r T) k * endpointAnchoredNorm (r T) 8 (F a) +
          ∫⁻ s in Ioc a b, ENNReal.ofReal (C * Real.exp (T-s)^(4-2*(k : ℤ))) * source s := by
  obtain ⟨C,hC,hClock⟩ := exists_generator_anchored_clock_bound hα hα₁ k e
  refine ⟨C,hC,?_⟩
  intro Ω _ P _ m r₀ a b T c hm hr hab hbT hc U r ht V F q source hR hGap hSta hSG
  obtain ⟨D,hD,hLocal⟩ := @ScreeningPotentialSection.exists_local_logScale_bounds
    Ω _ U m r₀ a b c hm hr hc hGap
  let B (s : ℝ) := ENNReal.ofReal (C * Real.exp (T-s)^(4-2*(k : ℤ))) * source s
  suffices hh : ∀ᵐ s ∂(volume.restrict (Ioc a b)), aritySpatialScale (r T) (Fintype.card (Fin k)) *
      endpointAnchoredNorm (r T) 8 (fun x : Fin k × Bool → UnitTorus ↦
        physicalFrozenCumulantGenerator P hm hr (ht T) U.operator x s) ≤ B s by
    simpa only [Fintype.card_fin] using physicalHeatCumulant_normalized_norm_le_of_local_gap (I := Fin k) P
      (r := r T) hm hr (ht T) hab U.bound_nonneg hD
      U.operator U.operator_norm_le U.operator_measurable hLocal 8 B hh
  simp only [Fintype.card_fin]
  rw [← restrict_Ioo_eq_restrict_Ioc]
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with s hs
  have hs' : s ∈ Icc a b := ⟨hs.1.le,hs.2.le⟩
  obtain ⟨d,hd,hU,hV,hH⟩ := hLocal s hs'
  have hu : ∀ ω, IsUnit (1 - U.operator ω * cutoffGreenLog m hm r₀ s) :=
    hU s (Metric.mem_ball_self hd)
  have hv (f : UnitTorusL2) : Measurable (fun ω ↦ V s ω f) :=
    measurable_ordinaryEffectivePath_apply hm hr U.operator U.bound_nonneg U.operator_norm_le
      U.operator_measurable hu f
  have hsT : s < T := hs.2.trans_le hbT
  have hs1 : r s ≤ 1 := (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hsT.le) hr.le).trans hR
  change aritySpatialScale (r T) k * endpointAnchoredNorm (r T) 8
    (fun x : Fin k × Bool → UnitTorus ↦ physicalFrozenCumulantGenerator P hm hr (ht T) U.operator x s) ≤ B s
  have hEq : (fun x : Fin k × Bool → UnitTorus ↦ physicalFrozenCumulantGenerator P hm hr (ht T)
      U.operator x s) = fun x ↦ ∑ i : Fin k, physicalHeatCumulant P (ht T)
        (ordinaryGeneratorSlots (V s) (cutoffHeatLog m hr s) i) x :=
    funext fun x ↦ physicalFrozenCumulantGenerator_eq_sum_generatorSlots P hm hr (ht T) U.operator x s
  rw [hEq]
  have hvb (ω : Ω) : ‖V s ω‖ ≤ D := hV s (Metric.mem_ball_self hd) ω
  exact @hClock Ω _ P _ m r₀ D hm.le hr s T hsT hs1 hD (V s) hv hvb
    (fun a x ↦ hSta s hs' a x) (fun i a x ↦ hSG s hs' i (ht s) a x)
    (fun i a x ↦ hSG s hs' i (ht T) a x)

end FixedMass

