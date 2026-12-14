import FixedMass.PhysicalCumulantValidMarks
import FixedMass.PhysicalOrdinaryClockInterval

/-! The screened interval estimate on the actual Gaussian--Poisson law.
The entry gap and scheduled ratio imply the complete fixed-stage gap. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Classical InnerProductSpace

noncomputable section
namespace FixedMass

local instance physicalValidOrdinaryIntervalUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem screenedOperator_eq_of_time_eq {m t u : ℝ} (hm : 0 < m)
    (ht : 0 < t) (hu : 0 < u) (h : t = u) (A : UnitTorusOperator) :
    screenedOperator m t hm ht A = screenedOperator m u hm hu A := by
  subst u
  rfl

set_option maxHeartbeats 1300000 in
theorem exists_physicalValidOrdinaryInterval_bound {α : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1/4)
    (k : ℕ) (e : Fin k × Bool ≃ Fin ((2*k-1)+1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {m r₀ δ ε B : ℝ} (hm : 0 < m) (hr : 0 < r₀) (hδ : 0 < δ) (hε : 0 < ε) (hB : 0 ≤ B)
      (strength counterterm L : ℝ) {n : ℕ} (Q : Fin n → ScreeningRadius)
      {a b T : ℝ} (hab : a ≤ b) (hbT : b ≤ T),
      let μ := physicalScreeningProductLaw P L Q
      let U := physicalScreeningValidOnProduct hm (clampedScreeningInitial hB strength ε counterterm
        (φ.sample W ε) (φ.measurable_sample W ε)) Q
      let r (s : ℝ) := Real.exp s*r₀
      let ht (s : ℝ) := mul_pos hα (sq_pos_of_pos (mul_pos (Real.exp_pos s) hr))
      let V := ordinaryEffectivePath hm r₀ U.operator
      let F (s : ℝ) := physicalHeatCumulant μ (ht T) (fun _ : Fin k ↦ V s)
      let q (s : ℝ) := physicalArityProfile μ (ht s) (V s) (r s) 8
      let source (s : ℝ) := ∑ i : Fin k, ordinaryHierarchySlotSource i (q s)
      r T ≤ 1 → (r b)^2 ≤ (1+δ/2)*(r a)^2 →
      (∀ ω, physicalScreeningGapAt m hm (mul_pos (Real.exp_pos a) hr) (3*δ) (U.operator ω)) →
      aritySpatialScale (r T) k * endpointAnchoredNorm (r T) 8 (F b) ≤
        aritySpatialScale (r T) k * endpointAnchoredNorm (r T) 8 (F a) +
          ∫⁻ s in Ioc a b, ENNReal.ofReal (C * Real.exp (T-s)^(4-2*(k : ℤ))) * source s := by
  obtain ⟨C,hC,h⟩ := exists_physicalOrdinary_clockInterval_bound hα hα₁ k e
  refine ⟨C,hC,?_⟩
  intro Ω _ P _ φ W m r₀ δ ε B hm hr hδ hε hB strength counterterm L n Q a b T hab hbT
    μ U r ht V F q source hR hRatio hEntry
  have hr' (s : ℝ) : 0 < r s := mul_pos (Real.exp_pos _) hr
  have hM : Monotone r := fun _ _ hab ↦ mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hab) hr.le
  let c := δ/(r b)^2
  have hc : 0 < c := div_pos hδ (sq_pos_of_pos (hr' b))
  have hGap (s : ℝ) (hs : s ∈ Icc a b) (ω : Ω × (Fin n → UnitTorusCandidate))
      (f : UnitTorusDomain) :
      c * ‖(f : UnitTorusL2)‖^2 ≤
        (⟪(f : UnitTorusL2), screenedOperator m (cutoffTime r₀ s) hm (cutoffTime_pos hr s)
          (U.operator ω) f⟫_ℂ).re := by
    have hBounds : (r s)^2 ≤ (r b)^2 := pow_le_pow_left₀ (hr' s).le (hM hs.2) _
    have hg := physicalScreeningGapAt_between hm (hr' a) (hr' s) hδ (hM hs.1)
      (hBounds.trans hRatio) (U.operator ω) (hEntry ω) f
    have hLower : c ≤ δ/(r s)^2 :=
      div_le_div_of_nonneg_left hδ.le (sq_pos_of_pos (hr' s)) hBounds
    have hEq : screenedOperator m (cutoffTime r₀ s) hm (cutoffTime_pos hr s) (U.operator ω) =
        screenedOperator m ((r s)^2) hm (sq_pos_of_pos (hr' s)) (U.operator ω) :=
      screenedOperator_eq_of_time_eq hm (cutoffTime_pos hr s) (sq_pos_of_pos (hr' s))
        (cutoffTime_eq_clockRadius_sq r₀ s) (U.operator ω)
    rw [hEq]
    exact (mul_le_mul_of_nonneg_right hLower (sq_nonneg _)).trans hg
  let U₀ := clampedScreeningInitial hB strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
  let Uraw := physicalScreeningOnProduct m hm U₀ Q
  let Vraw (s : ℝ) (ω : Ω × (Fin n → UnitTorusCandidate)) :=
    effectivePotential (cutoffGreen m (cutoffTime r₀ s) hm (cutoffTime_pos hr s)) (Uraw.operator ω)
  have hEff (s : ℝ) : V s = Vraw s ∘ validScreeningSample := by
    change ordinaryEffectivePath hm r₀ (physicalScreeningValidOnProduct hm U₀ Q).operator s = _
    rw [ordinaryEffectivePath_physicalScreeningValidOnProduct]
    congr 1
    have hK : cutoffGreenLog m hm r₀ s = cutoffGreen m (cutoffTime r₀ s) hm (cutoffTime_pos hr s) :=
      cutoffGreenPath_of_pos hm (cutoffTime_pos hr s)
    unfold ordinaryEffectivePath
    rw [hK]
  apply h μ hm hr hab hbT hc U hR hGap
  · intro s hs J _ y x
    have he := physicalEffectiveCumulant_translate (ht s) φ W m (cutoffTime r₀ s) hm
      (cutoffTime_pos hr s) hB hε strength counterterm L Q (fun _ : J ↦ false) x y
    change physicalHeatCumulant μ (ht s) (fun _ : J ↦ V s) ((y+·) ∘ x) =
      physicalHeatCumulant μ (ht s) (fun _ : J ↦ V s) x
    rw [hEff s,physicalHeatCumulant_comp_validScreeningSample P L Q (ht s) (fun _ : J ↦ Vraw s)]
    simpa only [physicalEffectiveCumulant,Bool.false_eq_true,if_false] using he
  · intro s hs i t hu y x
    change physicalHeatCumulant μ hu (ordinaryGeneratorSlots (V s) (cutoffHeatLog m hr s) i)
        ((y+·) ∘ x) =
      physicalHeatCumulant μ hu (ordinaryGeneratorSlots (V s) (cutoffHeatLog m hr s) i) x
    rw [hEff s,physicalHeatCumulant_validGeneratorSlots P L Q hu (Vraw s) (cutoffHeatLog m hr s) i]
    exact physicalOrdinaryGeneratorSlots_translate hm (cutoffTime_pos hr s) hu hε hB φ W
      strength counterterm L Q y (cutoffHeatLog m hr s) (torusTranslateOperator_cutoffHeatLog y hr s) i x

end FixedMass


