import FixedMass.PhysicalThirdDefectCrudeNorm
import FixedMass.PhysicalThirdDefectCutoffRadius
import FixedMass.PhysicalArityProfileValidMarks
import FixedMass.PhysicalArityMassHeatInvariant
import FixedMass.PhysicalScreenedClockGap

/-! The true third remainder in terms of the third arity on the same
valid physical interval. The covariance mass may use any fixed heat. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass Classical ENNReal

noncomputable section
namespace FixedMass

local instance physicalThirdDefectValidCrudeUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2600000 in
theorem exists_physicalThirdDefect_validInterval_crudeNorm_le {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
        {m r₀ ε B δ t : ℝ} (hm : 0 < m) (hr₀ : 0 < r₀) (hε : 0 < ε) (hB : 0 ≤ B)
        (hδ : 0 < δ) (ht : 0 < t) (strength counterterm L : ℝ) {n : ℕ} (Q : Fin n → ScreeningRadius)
        {u v : ℝ},
      let μ := physicalScreeningProductLaw P L Q
      let init := clampedScreeningInitial hB strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let U := physicalScreeningValidOnProduct hm init Q
      let raw := physicalScreeningOnProduct m hm init Q
      let r (s : ℝ) := Real.exp s*r₀
      let V := ordinaryEffectivePath hm r₀ U.operator
      let rawV := ordinaryEffectivePath hm r₀ raw.operator
      let b (s : ℝ) := physicalArityFullMass μ ht (rawV s) 2
      let ht₀ (s : ℝ) := mul_pos hα (cutoffTime_pos hr₀ s)
      let W₃ (s : ℝ) := ordinaryCumulantNorm 3 (r s) (physicalThirdDefectAtHeat μ (r₀ := r₀)
        hm (ht₀ s) raw.operator s)
      (r v)^2 ≤ (1+δ/2)*(r u)^2 →
      (∀ ω, physicalScreeningGapAt m hm (mul_pos (Real.exp_pos u) hr₀) (3*δ) (U.operator ω)) →
      ∀ s ∈ Icc u v, ∀ K : ℝ, 0 ≤ K → physicalArityProfile μ (ht₀ s) (V s) (r s) 8 3 ≤ ENNReal.ofReal K →
        W₃ s ≤ K+C*‖b s‖^2 := by
  obtain ⟨C,hC,hCrude⟩ := exists_physicalThirdDefect_crudeNorm_le hα
  refine ⟨C,hC,?_⟩
  intro Ω _ P _ φ W m r₀ ε B δ t hm hr₀ hε hB hδ ht strength counterterm L n Q u v
    μ init U raw r V rawV b ht₀ W₃ hRatio hPost s hs K hK hQ₃
  let c := δ/(r v)^2
  have hr (w : ℝ) : 0 < r w := mul_pos (Real.exp_pos _) hr₀
  have hc : 0 < c := div_pos hδ (sq_pos_of_pos (hr v))
  have hGap := physicalScreenedClock_closedInterval_gap hm hr₀ hδ U hRatio hPost
  obtain ⟨D,hD,hLocal⟩ := @ScreeningPotentialSection.exists_local_logScale_bounds
    _ _ U m r₀ u v c hm hr₀ hc hGap
  obtain ⟨d,hd,hUnit,hVb,_⟩ := hLocal s hs
  have hIn : s ∈ Metric.ball s d := Metric.mem_ball_self hd
  have hV : ∀ f, Measurable (fun ω ↦ V s ω f) := measurable_ordinaryEffectivePath_apply hm hr₀ U.operator
    U.bound_nonneg U.operator_norm_le U.operator_measurable (hUnit s hIn)
  let t₁ := mul_pos hα (sq_pos_of_pos (hr s))
  have hτ : cutoffTime r₀ s = (r s)^2 := cutoffTime_eq_clockRadius_sq r₀ s
  have hT : α*cutoffTime r₀ s = α*(r s)^2 := congrArg (α*·) hτ
  have hV' : rawV s = effectivePotential (cutoffGreen m (cutoffTime r₀ s) hm (cutoffTime_pos hr₀ s)) ∘ raw.operator := by
    have hK : cutoffGreenLog m hm r₀ s = cutoffGreen m (cutoffTime r₀ s) hm (cutoffTime_pos hr₀ s) :=
      cutoffGreenPath_of_pos hm (cutoffTime_pos hr₀ s)
    unfold rawV ordinaryEffectivePath
    rw [hK]
    rfl
  have hSta (x : UnitTorus) (y : Fin 3 × Bool → UnitTorus) :
      physicalHeatCumulant μ t₁ (fun _ : Fin 3 ↦ V s) ((x+·) ∘ y) =
        physicalHeatCumulant μ t₁ (fun _ : Fin 3 ↦ V s) y := by
    dsimp only [V,U,μ]
    rw [physicalHeatCumulant_validEffectivePath (I := Fin 3) P L Q (r₀ := r₀) hm t₁ init s]
    change physicalHeatCumulant μ t₁ (fun _ : Fin 3 ↦ rawV s) ((x+·) ∘ y) =
      physicalHeatCumulant μ t₁ (fun _ : Fin 3 ↦ rawV s) y
    rw [hV']
    exact physicalEffectiveCumulant_translate t₁ φ W m (cutoffTime r₀ s) hm (cutoffTime_pos hr₀ s)
      hB hε strength counterterm L Q (fun _ : Fin 3 ↦ false) y x
  have hQ : physicalArityProfile μ t₁ (V s) (r s) 8 3 ≤ ENNReal.ofReal K := by
    unfold physicalArityProfile at hQ₃ ⊢
    rw [← physicalHeatCumulant_eq_of_time_eq μ (ht₀ s) t₁ hT]
    exact hQ₃
  have hB' : physicalArityFullMass μ t₁ (V s) 2 = b s := by
    refine (physicalArityFullMass_two_eq_of_heat μ t₁ ht hD (V s) hV (hVb s hIn)).trans ?_
    exact physicalArityFullMass_validEffectivePath P L Q hm ht init s 2
  have hRaw := physicalThirdDefectAtHeat_validEffectivePath (r₀ := r₀) P L Q hm (ht₀ s) init s
  have hCut := physicalThirdDefectAtHeat_eq_of_time_eq (r₀ := r₀) μ hm (ht₀ s) t₁ hT U.operator s
  change ordinaryCumulantNorm 3 (r s) (physicalThirdDefectAtHeat μ (r₀ := r₀) hm (ht₀ s) raw.operator s) ≤ _
  rw [← hRaw,hCut]
  unfold physicalThirdDefectAtHeat
  rw [hτ,← hB']
  exact hCrude μ (hr s) hD (V s) hV (hVb s hIn) hSta K hK hQ

end FixedMass
