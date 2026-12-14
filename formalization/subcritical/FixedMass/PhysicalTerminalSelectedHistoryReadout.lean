import FixedMass.PhysicalFixedMassFromContinuation
import FixedMass.PhysicalContinuationPrefixBounds
import FixedMass.PhysicalTerminalScheduleGeometry
import FixedMass.PhysicalMarkedMixedClockAtRadius

/-! A selected terminal history carries the actual origin activation
probabilities and the terminal raw rough probability on its prefix laws. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass ENNReal Topology

noncomputable section
namespace FixedMass

local instance physicalTerminalSelectedHistoryReadoutFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 3500 in
theorem physicalSelectedTerminalHistory_origin_and_rough
    {Ω : Type} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    {m δ a α c B D strength ν cRough : ℝ} {k₀ : ℕ}
    (hm : 0 < m) (hδ : 0 < δ) (ha : 1 < a) (hα : 0 < α) (hc : 0 < c) (hD : 0 < D)
    (hB : 16 ≤ B) (hStep : a^2 ≤ 1+δ/2) (C : ℝ → ℝ)
    (d : PhysicalSelectedTerminalOrdinaryHistory P φ W hm hc ha hα hD B δ strength k₀ C)
    (hRoughRate : cRough ≤ d.tailRate) :
    let r := terminalPhysicalRadius
    let hr := terminalPhysicalRadius_pos
    let n (ε : ℝ) := screeningCount (terminalMicroscopicRadius c ε) a (r ε)
    let q (ε : ℝ) : Fin (n ε) → ScreeningRadius := geometricScreeningSteps (rFinal := r ε)
      (terminalMicroscopicRadius_pos hc ε) ha B δ
    let U (ε : ℝ) := clampedScreeningInitial hD.le strength ε (C ε) (φ.sample W ε) (φ.measurable_sample W ε)
    (∀ᶠ ε in cutoffFilter, ∀ i : Fin (n ε),
      ldBudget strength ν (scaleFraction ε c (q ε i).radius) ≤ d.rareRate ε i.val) →
    (∀ᶠ ε in cutoffFilter, ∀ i : Fin (n ε),
      physicalScreeningProductLaw (P : Measure Ω) (terminalLogScale ε) (physicalStagePrefix (q ε) i ∘ Fin.castSucc)
        {p | screeningEnergy m hm (q ε i) (physicalScreeningOnProduct m hm (U ε)
          (physicalStagePrefix (q ε) i ∘ Fin.castSucc)) p 0 < 5*(q ε i).delta} ≤
        ENNReal.ofReal (Real.exp (-(ldBudget strength ν (scaleFraction ε c (q ε i).radius))*terminalLogScale ε))) ∧
    (∀ᶠ ε in cutoffFilter,
      let μ := physicalScreeningProductLaw (P : Measure Ω) (terminalLogScale ε) (q ε)
      let A := physicalScreeningOnProduct m hm (U ε) (q ε)
      let K := cutoffGreen m (r ε^2) hm (pow_pos (hr ε) 2)
      let z := roughThreshold strength (terminalLogScale ε) k₀
      μ (physicalRoughKernelGood (mul_pos hα (sq_pos_of_pos (hr ε))) (r ε) z
        (fun p ↦ effectivePotential K (A.operator p)) 0)ᶜ ≤
          ENNReal.ofReal (Real.exp (-(cRough*terminalLogScale ε*z^2)))) := by
  intro r hr n q U hRate
  letI : IsProbabilityMeasure (P : Measure Ω) := inferInstance
  have hGeo := eventually_physicalTerminalSchedule_geometry φ hc ha hα hδ
    ((by norm_num : (0:ℝ) ≤ 16).trans hB) hStep
  have hRead : ∀ᶠ ε in cutoffFilter,
      (∀ i : Fin (n ε),
        physicalScreeningProductLaw (P : Measure Ω) (terminalLogScale ε) (physicalStagePrefix (q ε) i ∘ Fin.castSucc)
          {p | screeningEnergy m hm (q ε i) (physicalScreeningOnProduct m hm (U ε)
            (physicalStagePrefix (q ε) i ∘ Fin.castSucc)) p 0 < 5*(q ε i).delta} ≤
          ENNReal.ofReal (Real.exp (-(ldBudget strength ν (scaleFraction ε c (q ε i).radius))*terminalLogScale ε))) ∧
      (let μ := physicalScreeningProductLaw (P : Measure Ω) (terminalLogScale ε) (q ε)
       let A := physicalScreeningOnProduct m hm (U ε) (q ε)
       let K := cutoffGreen m (r ε^2) hm (pow_pos (hr ε) 2)
       let z := roughThreshold strength (terminalLogScale ε) k₀
       μ (physicalRoughKernelGood (mul_pos hα (sq_pos_of_pos (hr ε))) (r ε) z
         (fun p ↦ effectivePotential K (A.operator p)) 0)ᶜ ≤
           ENNReal.ofReal (Real.exp (-(cRough*terminalLogScale ε*z^2)))) := by
    filter_upwards [d.history,self_mem_nhdsWithin (s := Ioi (0 : ℝ)),hGeo,hRate,terminalLogScale_eventually_eq,
      tendsto_logCutoff_atTop.eventually_ge_atTop (1:ℝ)] with ε hDε hε hGeo hRate hL' hL
    have hε₀ : 0 < ε := hε
    let L := logCutoff ε
    let r₀ := c*ε
    let h₀ := mul_pos hc hε₀
    let S := terminalPhysicalClock c ε
    let s := physicalTerminalShootingClock a S
    let ζ := roughThreshold strength L k₀
    obtain ⟨_,hζ,hLower,hTail,hWeakRate,_,_,hHistory,hMean,hWeak⟩ := hDε hε₀
    have hRead := physicalContinuationData_prefix_bounds (P : Measure Ω) φ W (ε := ε)
      (show 0 ≤ L from zero_le_one.trans hL) hm h₀ hα hD.le strength (C ε) (q ε) s
      (physicalTerminalShootingClock_monotone ha.le) d.meanBand (d.tailConstant ε) (d.zMin ε) (d.zMax ε)
      (d.weakLower ε) (d.weakRate ε) (d.rareRate ε) (d.momentBefore ε) (d.momentJump ε)
      (i := n ε) le_rfl (u := 1) zero_le_one hζ hLower (hRoughRate.trans hTail) (hRoughRate.trans hWeakRate)
      hHistory hMean hWeak
    refine ⟨?_,?_⟩
    · intro i
      have hPrefix : physicalStagePrefix (q ε) i ∘ Fin.castSucc = q ε ∘ Fin.castLE i.isLt.le := by
        funext j
        exact congrArg (q ε) (Fin.ext rfl)
      rw [hL',hPrefix]
      exact (hRead.2 i.val i.isLt).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by
        simpa only [neg_mul] using neg_le_neg (mul_le_mul_of_nonneg_right (hRate i) (zero_le_one.trans hL)))))
    · obtain ⟨_,_,_,_,_,_,_,_,_,_,hN,_,_,_,_,_,_⟩ := hGeo hε₀
      have hn' : S ≤ ((n ε+1:ℕ):ℝ)*Real.log a := by
        simpa only [n,r,terminalMicroscopicRadius,if_pos hε₀] using hN.le
      have hEnd : s (n ε+1) = S := physicalTerminalShootingClock_eq_at_final hn'
      have hClock : s (n ε) ≤ S := (physicalTerminalShootingClock_monotone ha.le (Nat.le_succ (n ε))).trans_eq hEnd
      have hAt : S ∈ Icc (s (n ε)) (if n ε=n ε then s (n ε)+(s (n ε+1)-s (n ε))*(1:ℝ) else s (n ε+1)) := by
        rw [if_pos rfl,mul_one,add_sub_cancel,hEnd]
        exact ⟨hClock,le_rfl⟩
      have hTail' := (hRead.1 (n ε) le_rfl S hAt).1
      have hFull : q ε ∘ Fin.castLE (le_refl (n ε)) = q ε := by
        funext i
        exact congrArg (q ε) (Fin.ext rfl)
      rw [hFull] at hTail'
      let μ := physicalScreeningProductLaw (P : Measure Ω) L (q ε)
      letI : IsProbabilityMeasure μ := physicalScreeningProductLaw_isProbabilityMeasure (P : Measure Ω) L (q ε)
      let A := physicalScreeningOnProduct m hm (U ε) (q ε)
      have hRad : r₀*Real.exp S = r ε := (mul_comm _ _).trans (terminalPhysicalClock_radius_eq hc hε₀)
      let F (b : {x : ℝ // 0 < x}) : Prop :=
        μ (physicalRoughKernelGood (mul_pos hα (sq_pos_of_pos b.property)) b.1 ζ
          (fun ω => effectivePotential (cutoffGreen m (b.1^2) hm (pow_pos b.property 2)) (A.operator ω)) 0)ᶜ ≤
          ENNReal.ofReal (Real.exp (-(cRough*L*ζ^2)))
      have hAtClock : F ⟨r₀*Real.exp S,mul_pos h₀ (Real.exp_pos S)⟩ := by
        have hK := cutoffGreenLog_eq_of_radius hm h₀ (mul_pos h₀ (Real.exp_pos S)) rfl
        change μ.real (physicalRoughKernelGood (mul_pos hα (sq_pos_of_pos (mul_pos h₀ (Real.exp_pos S))))
          (r₀*Real.exp S) ζ (fun ω => effectivePotential (cutoffGreenLog m hm r₀ S) (A.operator ω)) 0)ᶜ ≤
            Real.exp (-(cRough*L*ζ^2)) at hTail'
        rw [hK] at hTail'
        dsimp only [F]
        rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
        exact ENNReal.ofReal_le_ofReal hTail'
      dsimp only
      rw [hL']
      exact (congrArg F (Subtype.ext hRad : (⟨r₀*Real.exp S,mul_pos h₀ (Real.exp_pos S)⟩ : {x : ℝ // 0 < x}) =
        ⟨r ε,hr ε⟩)).mp hAtClock
  exact ⟨hRead.mono fun _ h => h.1,hRead.mono fun _ h => h.2⟩

end FixedMass
