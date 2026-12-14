import FixedMass.PhysicalMarkedClockPathReference
import FixedMass.PhysicalMarkedResponsePartial
import FixedMass.PhysicalMarkedResponseBudget

/-! The exact marked response over the complete finite physical path,
including the last interval when no screening step takes place. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass Classical InnerProductSpace Interval BigOperators

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1500000 in
theorem physicalMarkedClockPath_reference_partial_le {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m r₀ t L : ℝ}
    (hm : 0 < m) (hr : 0 < r₀) (ht : 0 < t) (U₀ : ScreeningPotentialSection Ω)
    (n : ℕ) (Q : (i : ℕ) → Fin i → ScreeningRadius) (time : ℕ → ℝ)
    (hMon : Monotone time) (hZero : time 0=0) {T : ℝ} (hnT : time n ≤ T)
    {g κ D J c : ℝ} (hκ : 0 < κ) (hMargin : κ ≤ 1-rgCoefficient*g^2*T)
    (hD : 0 ≤ D) (hJ : 0 ≤ J) (hc : 0 < c) :
    let μ (i : ℕ) := physicalScreeningProductLaw P L (Q i)
    let U (i : ℕ) := physicalScreeningValidOnProduct hm U₀ (Q i)
    let b (i : ℕ) (s : ℝ) := physicalArityFullMass (μ i) ht (ordinaryEffectivePath hm r₀ (U i).operator s) 2
    let j (i : ℕ) := physicalMarkedClockMass (μ i) (r₀ := r₀) hm (U i).operator
    let E (i : ℕ) := physicalMarkedClockResidual (μ i) hm hr ht (U i).operator
    let next (i : ℕ) := if i=n then T else time (i+1)
    (∀ i ≤ n, ∀ s ∈ Icc (time i) (next i), ∀ ω (f : UnitTorusDomain),
      c*‖(f : UnitTorusL2)‖^2 ≤
        (⟪(f : UnitTorusL2),screenedOperator m (cutoffTime r₀ s) hm (cutoffTime_pos hr s) ((U i).operator ω) f⟫_ℂ).re) →
    (∀ i ≤ n, ∀ s ∈ Icc (time i) (next i), ‖b i s-(g^2/(1-rgCoefficient*g^2*s):ℝ)‖ ≤ D) →
    (∀ i ≤ n, ∀ s ∈ Icc (time i) (next i), ‖j i s‖ ≤ J) →
    ‖j n T-((1-rgCoefficient*g^2*T)^(-(1/4:ℝ)):ℝ)‖ ≤ κ^(-(1/4:ℝ))*
      (‖j 0 0-1‖+((∑ i ∈ Finset.range n, ∫ s in (time i)..(time (i+1)),‖E i s‖)+
        ∫ s in (time n)..T,‖E n s‖)+(∑ i ∈ Finset.range n, ‖j (i+1) (time (i+1))-j i (time (i+1))‖)+
        2*heatContractionConstant*D*J*T) := by
  intro μ U b j E next hGap hCov hBound
  have hRegular (i : ℕ) (hi : i ≤ n) :
      ContinuousOn (b i) (Icc (time i) (next i)) ∧
      ContinuousOn (j i) (Icc (time i) (next i)) ∧
      IntervalIntegrable (E i) volume (time i) (next i) ∧
      ∀ s ∈ Icc (time i) (next i),
        HasDerivAt (j i) (2*(heatContractionConstant:ℂ)*b i s*j i s+E i s) s := by
    letI : IsProbabilityMeasure (μ i) := physicalScreeningProductLaw_isProbabilityMeasure P L (Q i)
    have hIt : time i ≤ next i := by
      rcases hi.lt_or_eq with hi' | hi'
      · simpa only [next,if_neg hi'.ne] using hMon (Nat.le_succ i)
      · subst i
        simpa only [next,if_pos rfl] using hnT
    obtain ⟨D₀,hD₀,hLocal⟩ := (U i).exists_local_marked_logScale_bounds hm hr hc (hGap i hi)
    exact physicalMarkedClockResidual_closedInterval (μ i) hm hr ht hIt
      (U i).bound_nonneg hD₀ (U i).operator (U i).operator_norm_le (U i).operator_measurable hLocal
  exact marked_response_reference_of_covariance_partial_le n hMon hZero hnT hκ hMargin hD hJ b j E
    (fun i hi => (hRegular i hi).1) (fun i hi => (hRegular i hi).2.1)
    (fun i hi => (hRegular i hi).2.2.1)
    (fun i hi s hs => (hRegular i hi).2.2.2 s ⟨hs.1.le,hs.2.le⟩) hCov hBound

end FixedMass
