import FixedMass.PhysicalTerminalShootingClock
import FixedMass.PhysicalTerminalScheduleGap
import FixedMass.PhysicalCountertermContinuity

/-! The physical terminal schedule supplies the continuity and clock
conditions of the counterterm shooter. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass Topology

noncomputable section
namespace FixedMass

local instance physicalTerminalShootingContinuityUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2300000 in
theorem exists_eventually_physicalTerminalShooting_continuous_width_ge {m δ : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1/4) :
    ∃ B₀ : ℝ, 16 ≤ B₀ ∧
      ∀ {B : ℝ} (hBwidth : B₀ ≤ B) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {c a α Bclamp : ℝ} (hc : 0 < c) (ha : 1 < a) (hα : 0 < α) (hBclamp : 0 ≤ Bclamp)
      (hStep : a^2 ≤ 1+δ/2) (hSize : Bclamp*c^2 ≤ 1/8) (strength : ℝ),
      ∀ᶠ ε in cutoffFilter, ∀ hε : 0 < ε,
      let r₀ := c*ε
      let rFinal := terminalPhysicalRadius ε
      let h₀ := mul_pos hc hε
      let n := screeningCount r₀ a rFinal
      let q := geometricScreeningSteps (rFinal := rFinal) h₀ ha B δ
      let s := physicalTerminalShootingClock a (terminalPhysicalClock c ε)
      Monotone s ∧ s 0 = 0 ∧ s (n+1) = terminalPhysicalClock c ε ∧
      (∀ i : Fin n, cutoffTime r₀ (s (i.val+1)) = (q i).radius^2) ∧
      ∀ {cMin cMax : ℝ}, (∀ C ∈ Icc cMin cMax, |C| * r₀^2 ≤ 1/8) →
        (∀ (f : UnitTorusL2) i, i < 2*n+1 → ContinuousOn
          (uncurry (physicalCountertermMeanPiece P (logCutoff ε) m hm r₀ hBclamp strength ε
            (φ.sample W ε) (φ.measurable_sample W ε) q s f i)) (Icc cMin cMax ×ˢ Icc (0:ℝ) 1)) ∧
        (∀ C ∈ Icc cMin cMax, ∀ p, physicalScreeningGapAt m hm (terminalPhysicalRadius_pos ε) δ
          ((physicalScreeningValidOnProduct hm
            (clampedScreeningInitial hBclamp strength ε C (φ.sample W ε) (φ.measurable_sample W ε))
            q).operator p)) := by
  obtain ⟨B₀,hB₀,hGap⟩ := exists_eventually_physicalTerminalSchedule_gap_width_ge hm hδ hδsmall
  refine ⟨B₀,hB₀,?_⟩
  intro B hBwidth Ω _ P _ φ W c a α Bclamp hc ha hα hBclamp hStep hSize strength
  have hB : 0 ≤ B := (by norm_num : (0:ℝ) ≤ 16).trans (hB₀.trans hBwidth)
  filter_upwards [hGap hBwidth φ W hc ha hα hBclamp hStep hSize strength,
    eventually_physicalTerminalShootingClock_geometry φ hc ha hα hδ hB hStep] with ε hGap' hGeo
  intro hε r₀ rFinal h₀ n q s
  obtain ⟨hs,hZero,hEnd,hPrefix,_,hRad,hCut,hRatio⟩ := hGeo hε
  refine ⟨hs,hZero,hEnd,hCut,?_⟩
  intro cMin cMax hTerm
  refine ⟨?_,fun C hC ↦ (hGap' hε C (hTerm C hC)).2⟩
  intro f i hi
  refine physicalCountertermMeanPiece_continuousOn_of_entry_gap P (logCutoff ε) m hm h₀ hBclamp strength ε
    (φ.sample W ε) (φ.measurable_sample W ε) q s hs f hδ hRad hRatio ?_ i hi
  intro C hC j hj p
  have hh := (hGap' hε C (hTerm C hC)).1 j hj p
  have hQ : physicalScreeningPrefixes q ⟨r₀,h₀,B*r₀,δ⟩ j = q ∘ Fin.castLE hj :=
    physicalScreeningPrefixes_of_le q _ hj
  have hR : Real.exp (s j)*r₀ = Real.exp ((j:ℝ)*Real.log a)*r₀ := by
    change (fun u ↦ Real.exp u*r₀) (s j) = _
    exact congrArg (fun u ↦ Real.exp u*r₀) (hPrefix j hj)
  rw [hQ] at hh
  exact (physicalScreeningGapAt_congr_radius hm hR _).mpr hh

end FixedMass
