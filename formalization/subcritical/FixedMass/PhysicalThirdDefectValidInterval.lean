import FixedMass.PhysicalThirdDefectDuhamel
import FixedMass.PhysicalThirdDefectSourceClockBound
import FixedMass.PhysicalScreenedClockGap
import FixedMass.PhysicalCumulantValidMarks

/-! Third defect on an actual screened interval with a valid-mark
representative and the complete transported source bound. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass Classical ENNReal InnerProductSpace

noncomputable section
namespace FixedMass

local instance physicalThirdDefectValidIntervalUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2600000 in
theorem exists_validThirdDefectInterval_le {α : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1 / 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {m r₀ ε B δ : ℝ} (hm : 0 < m) (hr₀ : 0 < r₀) (hε : 0 < ε) (hB : 0 ≤ B) (hδ : 0 < δ)
      (strength counterterm L : ℝ) {n : ℕ} (Q : Fin n → ScreeningRadius)
      {a b T : ℝ} (hab : a ≤ b) (hbT : b ≤ T) (D : ℝ → ℝ),
      let μ := physicalScreeningProductLaw P L Q
      let U := physicalScreeningValidOnProduct hm (clampedScreeningInitial hB strength ε counterterm
        (φ.sample W ε) (φ.measurable_sample W ε)) Q
      let r (s : ℝ) := Real.exp s*r₀
      let R := r T
      let ht := mul_pos hα (cutoffTime_pos hr₀ T)
      let hs (s : ℝ) := mul_pos hα (cutoffTime_pos hr₀ s)
      let V := ordinaryEffectivePath hm r₀ U.operator
      let q (s : ℝ) := physicalArityProfile μ (hs s) (V s) (r s) 8
      let Z (s : ℝ) := ENNReal.ofReal (ordinaryCumulantNorm 2 (r s) (removeCumulantDiagonal (α*cutoffTime r₀ s)
        (physicalRelativeCumulant μ (hs s) (fun _ : Fin 2 ↦ V s) coarseCovarianceOrder)))
      let B₀ (s : ℝ) := physicalArityFullMass μ ht (V s) 2
      let dB (s : ℝ) := ∫ x : Fin 2 × Bool → UnitTorus,physicalFrozenCumulantGenerator μ hm hr₀ ht U.operator x s
      let F := physicalThirdDefectAtHeat μ (r₀ := r₀) hm ht U.operator
      R ≤ 1 →
      (r b)^2 ≤ (1+δ/2)*(r a)^2 →
      (∀ ω, physicalScreeningGapAt m hm (mul_pos (Real.exp_pos a) hr₀) (3*δ) (U.operator ω)) →
      IntegrableOn (fun s ↦ C*Real.exp (-2*(T-s))*D s) (Ioc a b) →
      (∀ s ∈ Ioo a b, 0 ≤ D s ∧ q s 4+q s 1*q s 3+Z s*(2*q s 2+Z s)+
        ENNReal.ofReal (m*cutoffTime r₀ s*‖B₀ s‖^2+2*‖B₀ s‖*‖dB s‖) ≤ ENNReal.ofReal (D s)) →
      ordinaryCumulantNorm 3 R (F b) ≤ ordinaryCumulantNorm 3 R (F a)+
        ∫ s in Ioc a b,C*Real.exp (-2*(T-s))*D s := by
  obtain ⟨C,hC,h⟩ := exists_physicalThirdDefectSource_clockNorm_le hα hα₁
  refine ⟨C,hC,?_⟩
  intro Ω _ P _ φ W m r₀ ε B δ hm hr₀ hε hB hδ strength counterterm L n Q a b T hab hbT D
    μ U r R ht hs V q Z B₀ dB F hR hRatio hEntry hDI hD
  have hr (s : ℝ) : 0 < r s := mul_pos (Real.exp_pos _) hr₀
  have hMon : Monotone r := fun _ _ hab ↦ mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hab) hr₀.le
  let c := δ/(r b)^2
  have hc : 0 < c := div_pos hδ (sq_pos_of_pos (hr b))
  have hgap := physicalScreenedClock_closedInterval_gap hm hr₀ hδ U hRatio hEntry
  obtain ⟨M,hM,hLocal⟩ := @ScreeningPotentialSection.exists_local_logScale_bounds
    _ _ U m r₀ a b c hm hr₀ hc hgap
  let G := physicalThirdDefectSourceAtHeat μ hm hr₀ ht U.operator
  obtain ⟨_,hGI,hBound⟩ := physicalThirdDefectAtHeat_weighted_duhamel μ hm hr₀ ht (hr T) hab
    U.bound_nonneg hM U.operator U.operator_norm_le U.operator_measurable hLocal
  refine hBound.trans (add_le_add_left ?_ _)
  refine integral_mono_ae (μ := (volume : Measure ℝ).restrict (Ioc a b)) hGI hDI ?_
  rw [← restrict_Ioo_eq_restrict_Ioc]
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with s hsin
  have hsT : s < T := hsin.2.trans_le hbT
  obtain ⟨d,hd,hU',hV',_⟩ := hLocal s ⟨hsin.1.le,hsin.2.le⟩
  have hsd : s ∈ Metric.ball s d := Metric.mem_ball_self hd
  have hVm := measurable_ordinaryEffectivePath_apply hm hr₀ U.operator U.bound_nonneg
    U.operator_norm_le U.operator_measurable (hU' s hsd)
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
  have hS {I : Type} [Fintype I] (v : UnitTorus) (x : I × Bool → UnitTorus) :
      physicalHeatCumulant μ (hs s) (fun _ : I ↦ V s) ((v+·) ∘ x) =
        physicalHeatCumulant μ (hs s) (fun _ : I ↦ V s) x := by
    rw [hEff,physicalHeatCumulant_comp_validScreeningSample P L Q (hs s) (fun _ : I ↦ Vraw)]
    exact physicalEffectiveCumulant_translate (hs s) φ W m (cutoffTime r₀ s) hm (cutoffTime_pos hr₀ s)
      hB hε strength counterterm L Q (fun _ : I ↦ false) x v
  have hGenS (i : Fin 3) (v : UnitTorus) (x : Fin 3 × Bool → UnitTorus) :
      physicalHeatCumulant μ (hs s) (ordinaryGeneratorSlots (V s) (cutoffHeatLog m hr₀ s) i) ((v+·) ∘ x) =
        physicalHeatCumulant μ (hs s) (ordinaryGeneratorSlots (V s) (cutoffHeatLog m hr₀ s) i) x := by
    rw [hEff,physicalHeatCumulant_validGeneratorSlots P L Q (hs s) Vraw (cutoffHeatLog m hr₀ s) i]
    exact physicalOrdinaryGeneratorSlots_translate hm (cutoffTime_pos hr₀ s) (hs s) hε hB φ W
      strength counterterm L Q v (cutoffHeatLog m hr₀ s) (torusTranslateOperator_cutoffHeatLog v hr₀ s) i x
  have hh := h μ hm hr₀ hsT hM U.operator hVm (hV' s hsd) ((hMon hsT.le).trans hR) hS hGenS
  refine (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg hC (Real.exp_pos _).le) (hD s hsin).1)).1 ?_
  rw [ENNReal.ofReal_mul (mul_nonneg hC (Real.exp_pos _).le)]
  exact hh.trans (mul_le_mul_left' (hD s hsin).2 _)

end FixedMass
