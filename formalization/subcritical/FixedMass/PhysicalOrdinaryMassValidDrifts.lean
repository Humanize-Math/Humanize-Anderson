import FixedMass.PhysicalMeanMassRemainder
import FixedMass.PhysicalCovarianceMassCanonical
import FixedMass.PhysicalArityProfileValidMarks
import FixedMass.PhysicalScreenedClockGap
import FixedMass.PhysicalArityMassHeatInvariant

/-! The two actual diagonal drifts on a valid physical interval. The
exterior observation heat used to define their masses can be fixed. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass Classical Topology

noncomputable section
namespace FixedMass

local instance physicalOrdinaryMassValidDriftsUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2600000 in
theorem exists_physicalOrdinaryMassValidDrifts_le {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1 / 4) :
    ∃ C K H : ℝ, 0 ≤ C ∧ 0 ≤ K ∧ 0 ≤ H ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
        {m r₀ ε B δ t : ℝ} (hm : 0 < m) (hr₀ : 0 < r₀) (hε : 0 < ε) (hB : 0 ≤ B)
        (hδ : 0 < δ) (ht : 0 < t) (strength counterterm L : ℝ) {n : ℕ} (Q : Fin n → ScreeningRadius)
        {u v : ℝ},
      let μ := physicalScreeningProductLaw P L Q
      let U₀ := clampedScreeningInitial hB strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let U := physicalScreeningValidOnProduct hm U₀ Q
      let raw := physicalScreeningOnProduct m hm U₀ Q
      let r (s : ℝ) := Real.exp s*r₀
      let V := ordinaryEffectivePath hm r₀ U.operator
      let rawV := ordinaryEffectivePath hm r₀ raw.operator
      let a (s : ℝ) := ((r s)^2 : ℝ)*physicalArityFullMass μ ht (rawV s) 1
      let b (s : ℝ) := physicalArityFullMass μ ht (rawV s) 2
      let ht₀ (s : ℝ) := mul_pos hα (cutoffTime_pos hr₀ s)
      let Z (s : ℝ) := ordinaryCumulantNorm 2 (r s) (removeCumulantDiagonal (α*(r s)^2)
        (physicalRelativeCumulant μ (ht₀ s) (fun _ : Fin 2 ↦ rawV s) coarseCovarianceOrder))
      let W₃ (s : ℝ) := ordinaryCumulantNorm 3 (r s) (physicalThirdDefectAtHeat μ (r₀ := r₀)
        hm (ht₀ s) raw.operator s)
      (r v)^2 ≤ 1/2 →
      (r v)^2 ≤ (1+δ/2)*(r u)^2 →
      (∀ ω, physicalScreeningGapAt m hm (mul_pos (Real.exp_pos u) hr₀) (3*δ) (U.operator ω)) →
      ∀ s ∈ Icc u v, ∃ da db : ℂ, HasDerivAt a da s ∧ HasDerivAt b db s ∧
        ‖da-(2*a s+(2*heatContractionConstant : ℝ)*b s)‖ ≤
          C*Z s+(K*Real.exp (-(16*(r s)^2)⁻¹)+2*heatContractionConstant*(m*(r s)^2))*‖b s‖+2*‖a s‖^2 ∧
        ‖db-(Real.exp (-(m*(r s)^2)) : ℂ)*
          ((8*taggedHeatI 1 ((r s)^2)+4*taggedHeatJ 1 ((r s)^2) : ℝ)*(b s)^2+8*a s*b s)‖ ≤ H*W₃ s := by
  obtain ⟨C,K,hC,hK,hMean⟩ := exists_physicalMeanMass_hasDerivAt_remainder hα hα'
  obtain ⟨H,hH,hCov⟩ := exists_physicalCovarianceMass_hasDerivAt_canonicalDefect_le hα hα'
  refine ⟨C,K,H,hC,hK,hH,?_⟩
  intro Ω _ P _ φ W m r₀ ε B δ t hm hr₀ hε hB hδ ht strength counterterm L n Q u v
    μ U₀ U raw r V rawV a b ht₀ Z W₃ hrHalf hRatio hPost s hs
  let c := δ/(r v)^2
  have hr (w : ℝ) : 0 < r w := mul_pos (Real.exp_pos _) hr₀
  have hc : 0 < c := div_pos hδ (sq_pos_of_pos (hr v))
  have hGap := physicalScreenedClock_closedInterval_gap hm hr₀ hδ U hRatio hPost
  obtain ⟨D,hD,hLocal⟩ := @ScreeningPotentialSection.exists_local_logScale_bounds
    _ _ U m r₀ u v c hm hr₀ hc hGap
  obtain ⟨d,hd,hUnit,hVb,hHb⟩ := hLocal s hs
  have hMon : Monotone r := fun _ _ hab ↦ mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hab) hr₀.le
  have hrSmall : (r s)^2 ≤ 1/2 := (pow_le_pow_left₀ (hr s).le (hMon hs.2) 2).trans hrHalf
  have hrOne : r s ≤ 1 := by nlinarith only [hrSmall,sq_nonneg (r s-1)]
  have hK' : cutoffGreenLog m hm r₀ s = cutoffGreen m (cutoffTime r₀ s) hm (cutoffTime_pos hr₀ s) :=
    cutoffGreenPath_of_pos hm (cutoffTime_pos hr₀ s)
  let V₀ (ω : Ω × (Fin n → UnitTorusCandidate)) :=
    effectivePotential (cutoffGreen m (cutoffTime r₀ s) hm (cutoffTime_pos hr₀ s)) (raw.operator ω)
  have heff : rawV s = V₀ := by
    unfold rawV ordinaryEffectivePath
    rw [hK']
  have hSta {I : Type} [Fintype I] (x : UnitTorus) (y : I × Bool → UnitTorus) :
      physicalHeatCumulant μ (ht₀ s) (fun _ : I ↦ V s) ((x+·) ∘ y) =
        physicalHeatCumulant μ (ht₀ s) (fun _ : I ↦ V s) y := by
    dsimp only [V,U,μ]
    rw [physicalHeatCumulant_validEffectivePath (I := I) P L Q (r₀ := r₀) hm (ht₀ s) U₀ s]
    change physicalHeatCumulant μ (ht₀ s) (fun _ : I ↦ rawV s) ((x+·) ∘ y) =
      physicalHeatCumulant μ (ht₀ s) (fun _ : I ↦ rawV s) y
    rw [heff]
    exact physicalEffectiveCumulant_translate (ht₀ s) φ W m (cutoffTime r₀ s) hm
      (cutoffTime_pos hr₀ s) hB hε strength counterterm L Q (fun _ : I ↦ false) y x
  obtain ⟨da,hDa,hA⟩ := @hMean _ _ μ _ m r₀ s d U.bound D hm hr₀ hd U.bound_nonneg hD
    U.operator U.operator_norm_le U.operator_measurable hrSmall hUnit hVb hHb hSta
  obtain ⟨db,hDb,hB'⟩ := @hCov _ _ μ _ m r₀ s d U.bound D hm hr₀ hd U.bound_nonneg hD
    U.operator U.operator_norm_le U.operator_measurable hrOne hUnit hVb hHb hSta
  have he (k : ℕ) (w : ℝ) : physicalArityFullMass μ ht (rawV w) k = physicalArityFullMass μ ht (V w) k :=
    (physicalArityFullMass_validEffectivePath P L Q hm ht U₀ w k).symm
  have hEach (w : ℝ) (hw : w ∈ Metric.ball s d) :
      a w = ((r w)^2 : ℝ)*physicalArityFullMass μ (ht₀ s) (V w) 1 ∧
      b w = physicalArityFullMass μ (ht₀ s) (V w) 2 := by
    have hMeas := measurable_ordinaryEffectivePath_apply hm hr₀ U.operator U.bound_nonneg
      U.operator_norm_le U.operator_measurable (hUnit w hw)
    have h₁ := physicalArityFullMass_one_eq_of_heat μ ht (ht₀ s) hD (V w) hMeas (hVb w hw)
    have h₂ := physicalArityFullMass_two_eq_of_heat μ ht (ht₀ s) hD (V w) hMeas (hVb w hw)
    exact ⟨congrArg (fun z : ℂ ↦ ((r w)^2 : ℝ)*z) ((he 1 w).trans h₁),(he 2 w).trans h₂⟩
  have hs' : s ∈ Metric.ball s d := Metric.mem_ball_self hd
  have hAev : a =ᶠ[𝓝 s] fun w ↦ ((r w)^2 : ℝ)*physicalArityFullMass μ (ht₀ s) (V w) 1 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hs'] with w hw
    exact (hEach w hw).1
  have hBev : b =ᶠ[𝓝 s] fun w ↦ physicalArityFullMass μ (ht₀ s) (V w) 2 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hs'] with w hw
    exact (hEach w hw).2
  have hz : physicalRelativeCumulant μ (ht₀ s) (fun _ : Fin 2 ↦ V s) coarseCovarianceOrder =
      physicalRelativeCumulant μ (ht₀ s) (fun _ : Fin 2 ↦ rawV s) coarseCovarianceOrder :=
    physicalRelativeCumulant_validEffectivePath P L Q hm (ht₀ s) U₀ s coarseCovarianceOrder
  have h₃ : physicalThirdDefectAtHeat μ (r₀ := r₀) hm (ht₀ s) U.operator s =
      physicalThirdDefectAtHeat μ (r₀ := r₀) hm (ht₀ s) raw.operator s :=
    physicalThirdDefectAtHeat_validEffectivePath P L Q hm (ht₀ s) U₀ s
  refine ⟨da,db,hDa.congr_of_eventuallyEq hAev,hDb.congr_of_eventuallyEq hBev,?_,?_⟩
  · dsimp only [Z]
    rw [(hEach s hs').1,(hEach s hs').2,← hz]
    exact hA
  · dsimp only [W₃]
    rw [(hEach s hs').1,(hEach s hs').2,← h₃]
    have hτ : cutoffTime r₀ s = (r s)^2 := cutoffTime_eq_clockRadius_sq r₀ s
    change _ ≤ H*ordinaryCumulantNorm 3 (r s) (fun z ↦
      physicalRelativeCumulant μ (ht₀ s) (fun _ : Fin 3 ↦ V s) taggedThirdCompleteEndpointOrder4.symm z -
        (physicalArityFullMass μ (ht₀ s) (V s) 2)^2*
          physicalThirdTreeAtHeat (α*cutoffTime r₀ s) (cutoffTime r₀ s) z)
    have hTree : physicalThirdTreeAtHeat (α*cutoffTime r₀ s) (cutoffTime r₀ s) =
        physicalThirdTreeProfile α (r s) := by rw [hτ]; rfl
    rw [hTree]
    exact hB'

end FixedMass
