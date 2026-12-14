import FixedMass.PhysicalCumulantValidMarks
import FixedMass.PhysicalProjectedMeanClock
import FixedMass.PhysicalProjectedCumulantInterval
import FixedMass.PhysicalScreeningFlowGap
import FixedMass.PhysicalActualProjectedGenerator

/-! Weighted projected mean on a fixed physical screened interval,
including the decay of the term quadratic in the mean remainder. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass Classical InnerProductSpace

noncomputable section
namespace FixedMass

local instance physicalValidProjectedMeanUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1500000 in
theorem exists_validProjectedMeanInterval_le {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1 / 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {m r₀ ε B : ℝ} (hm : 0 < m) (hr₀ : 0 < r₀) (hε : 0 < ε) (hB : 0 ≤ B)
      (strength counterterm L : ℝ) {n : ℕ} (Q : Fin n → ScreeningRadius)
      {a b T c : ℝ} (hab : a ≤ b) (hbT : b ≤ T) (hc : 0 < c) (D : ℝ → ℝ),
      let μ := physicalScreeningProductLaw P L Q
      let U := physicalScreeningValidOnProduct hm (clampedScreeningInitial hB strength ε counterterm
        (φ.sample W ε) (φ.measurable_sample W ε)) Q
      let r (s : ℝ) := Real.exp s*r₀
      let hT := mul_pos hα (sq_pos_of_pos (mul_pos (Real.exp_pos T) hr₀))
      let V := ordinaryEffectivePath hm r₀ U.operator
      let Y (s : ℝ) := physicalRelativeCumulant μ (mul_pos hα (cutoffTime_pos hr₀ s))
        (fun _ : Fin 1 ↦ V s) physicalMeanEndpointOrder
      let Z (s : ℝ) := physicalRelativeCumulant μ (mul_pos hα (cutoffTime_pos hr₀ s))
        (fun _ : Fin 2 ↦ V s) coarseCovarianceOrder
      let y (s : ℝ) := ordinaryCumulantNorm 1 (r s) (removeCumulantDiagonal (α*cutoffTime r₀ s) (Y s))
      let z (s : ℝ) := ordinaryCumulantNorm 2 (r s) (removeCumulantDiagonal (α*cutoffTime r₀ s) (Z s))
      let A (s : ℝ) := (r s)^2*‖physicalArityFullMass μ (mul_pos hα (cutoffTime_pos hr₀ s)) (V s) 1‖
      let F (s : ℝ) := physicalRelativeCumulant μ hT (fun _ : Fin 1 ↦ V s) physicalMeanEndpointOrder
      let Yout (s : ℝ) := ordinaryCumulantNorm 1 (r T) (removeCumulantDiagonal (α*(r T)^2) (F s))
      r T ≤ 1 →
      (∀ s ∈ Icc a b, ∀ ω (f : UnitTorusDomain), c*‖(f : UnitTorusL2)‖^2 ≤
        (⟪(f : UnitTorusL2), screenedOperator m (cutoffTime r₀ s) hm (cutoffTime_pos hr₀ s)
          (U.operator ω) f⟫_ℂ).re) →
      IntegrableOn D (Ioc a b) →
      (∀ s ∈ Ioo a b, z s+((A s)^2+A s*y s+(r s/r T)^2*(y s)^2) ≤ D s) →
      Yout b ≤ Yout a+C*∫ s in Ioc a b,D s := by
  obtain ⟨C,hC,h⟩ := exists_physicalProjectedMeanGenerator_atOutput_le hα hα'
  refine ⟨C,hC,?_⟩
  intro Ω _ P _ φ W m r₀ ε B hm hr₀ hε hB strength counterterm L n Q a b T c hab hbT hc D
    μ U r hT V Y Z y z A F Yout hR hGap hDI hBound
  obtain ⟨M,hM,hLocal⟩ := @ScreeningPotentialSection.exists_local_logScale_bounds
    _ _ U m r₀ a b c hm hr₀ hc hGap
  have hrT : 0 < r T := mul_pos (Real.exp_pos _) hr₀
  let e := physicalMeanEndpointOrder
  let N (E : (Fin 1 → UnitTorus) → ℂ) := ordinaryCumulantNorm 1 (r T)
    (removeCumulantDiagonal (α*(r T)^2) E)
  let G (s : ℝ) (u : Fin 1 → UnitTorus) := physicalFrozenCumulantGenerator μ hm hr₀ hT U.operator
    (Fin.cons 0 u ∘ e) s
  have hDuhamel := @physicalProjectedCumulant_add_integral_norm_le
    (Ω × (Fin n → UnitTorusCandidate)) (Fin 1) _ _ μ _ m r₀ (r T) (α*(r T)^2) a b U.bound M hm hr₀ hrT hT
    hab U.bound_nonneg hM U.operator U.operator_norm_le U.operator_measurable hLocal 1 e (4-2*(1:ℤ))
  have hGI : IntegrableOn (fun s ↦ N (G s)) (Ioc a b) := hDuhamel.1
  have hE : Yout b ≤ Yout a+∫ s in Ioc a b,N (G s) := hDuhamel.2
  refine hE.trans (add_le_add_left ?_ _)
  rw [← integral_const_mul]
  refine integral_mono_ae (μ := (volume : Measure ℝ).restrict (Ioc a b)) hGI (hDI.const_mul C) ?_
  rw [← restrict_Ioo_eq_restrict_Ioc]
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with s hs
  have hsT : s < T := hs.2.trans_le hbT
  have hRs : r s ≤ 1 := (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hsT.le) hr₀.le).trans hR
  obtain ⟨d,hd,hU',hV',hT'⟩ := hLocal s ⟨hs.1.le,hs.2.le⟩
  have hsd : s ∈ Metric.ball s d := Metric.mem_ball_self hd
  have hVm := measurable_ordinaryEffectivePath_apply hm hr₀ U.operator U.bound_nonneg
    U.operator_norm_le U.operator_measurable (hU' s hsd)
  let hs' := mul_pos hα (cutoffTime_pos hr₀ s)
  let U₀ := clampedScreeningInitial hB strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
  let Uraw := physicalScreeningOnProduct m hm U₀ Q
  let Vraw (ω : Ω × (Fin n → UnitTorusCandidate)) :=
    effectivePotential (cutoffGreen m (cutoffTime r₀ s) hm (cutoffTime_pos hr₀ s)) (Uraw.operator ω)
  have hEff : V s = Vraw ∘ validScreeningSample := by
    change ordinaryEffectivePath hm r₀ (physicalScreeningValidOnProduct hm U₀ Q).operator s = _
    rw [ordinaryEffectivePath_physicalScreeningValidOnProduct]
    congr 1
    have hK : cutoffGreenLog m hm r₀ s = cutoffGreen m (cutoffTime r₀ s) hm (cutoffTime_pos hr₀ s) :=
      cutoffGreenPath_of_pos hm (cutoffTime_pos hr₀ s)
    unfold ordinaryEffectivePath
    rw [hK]
  have hS {J : Type} [Fintype J] (v : UnitTorus) (x : J × Bool → UnitTorus) :
      physicalHeatCumulant μ hs' (fun _ : J ↦ V s) ((v+·) ∘ x) =
        physicalHeatCumulant μ hs' (fun _ : J ↦ V s) x := by
    rw [hEff,physicalHeatCumulant_comp_validScreeningSample P L Q hs' (fun _ : J ↦ Vraw)]
    exact physicalEffectiveCumulant_translate hs' φ W m (cutoffTime r₀ s) hm (cutoffTime_pos hr₀ s)
        hB hε strength counterterm L Q (fun _ : J ↦ false) x v
  have hRef {J : Type} [Fintype J] (x : J × Bool → UnitTorus) :
      physicalHeatCumulant μ hs' (fun _ : J ↦ V s) (Neg.neg ∘ x) =
        physicalHeatCumulant μ hs' (fun _ : J ↦ V s) x := by
    rw [hEff,physicalHeatCumulant_comp_validScreeningSample P L Q hs' (fun _ : J ↦ Vraw)]
    exact physicalEffectiveCumulant_reflect hs' φ W m (cutoffTime r₀ s) hm (cutoffTime_pos hr₀ s)
        hB hε strength counterterm L Q (fun _ : J ↦ false) x
  have hEven {k n : ℕ} (f : Fin k × Bool ≃ Fin (n+1)) (u : Fin n → UnitTorus) :
      physicalRelativeCumulant μ hs' (fun _ : Fin k ↦ V s) f (-u) =
        physicalRelativeCumulant μ hs' (fun _ : Fin k ↦ V s) f u := by
    have hh : Fin.cons (α := fun _ ↦ UnitTorus) 0 (-u) ∘ f = Neg.neg ∘ (Fin.cons 0 u ∘ f) := by
      funext j
      simp only [Function.comp_apply]
      cases f j using Fin.cases <;> simp only [Fin.cons_zero,neg_zero,Fin.cons_succ,Pi.neg_apply]
    unfold physicalRelativeCumulant
    rw [hh,hRef]
  have hStaGen (i : Fin 1) (v : UnitTorus) (x : Fin 1 × Bool → UnitTorus) :
      physicalHeatCumulant μ hs' (ordinaryGeneratorSlots (V s) (cutoffHeatLog m hr₀ s) i) ((v+·) ∘ x) =
        physicalHeatCumulant μ hs' (ordinaryGeneratorSlots (V s) (cutoffHeatLog m hr₀ s) i) x := by
    rw [hEff,physicalHeatCumulant_validGeneratorSlots P L Q hs' Vraw (cutoffHeatLog m hr₀ s) i]
    exact physicalOrdinaryGeneratorSlots_translate hm (cutoffTime_pos hr₀ s) hs' hε hB φ W
      strength counterterm L Q v (cutoffHeatLog m hr₀ s) (torusTranslateOperator_cutoffHeatLog v hr₀ s) i x
  have hh := h μ hm.le hr₀ hsT hM (V s) hVm (hV' s hsd) hRs hS
    (hEven physicalMeanEndpointOrder) (hEven coarseCovarianceOrder) hStaGen
  have hG' : G s = fun w ↦ ∑ i : Fin 1,
      physicalRelativeCumulant μ (mul_pos hα (cutoffTime_pos hr₀ T))
        (ordinaryGeneratorSlots (V s) (cutoffHeatLog m hr₀ s) i) e w := by
    funext w
    unfold G physicalRelativeCumulant
    rw [physicalFrozenCumulantGenerator_eq_sum_generatorSlots]
    apply Finset.sum_congr rfl
    intro i hi
    rw [physicalHeatCumulant_eq_of_time_eq μ hT (mul_pos hα (cutoffTime_pos hr₀ T))
      (congrArg (α*·) (cutoffTime_eq_clockRadius_sq r₀ T).symm)]
  rw [hG']
  exact hh.trans (mul_le_mul_of_nonneg_left (hBound s hs) hC)

end FixedMass

