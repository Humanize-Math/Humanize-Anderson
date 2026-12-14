import FixedMass.PhysicalMarkedClockPathPartial
import FixedMass.PhysicalMarkedResponseErrorRate

/-! The finite physical response under pointwise residual and jump
envelopes on its actual screening clock. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass Classical InnerProductSpace Interval BigOperators

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1500000 in
theorem physicalMarkedClockPath_reference_from_envelope_le {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m r₀ t L : ℝ}
    (hm : 0 < m) (hr : 0 < r₀) (ht : 0 < t) (U₀ : ScreeningPotentialSection Ω)
    (n : ℕ) (Q : (i : ℕ) → Fin i → ScreeningRadius) (time : ℕ → ℝ)
    (hMon : Monotone time) (hZero : time 0=0) {T : ℝ} (hnT : time n ≤ T)
    {g κ D J c P₀ P₁ S₀ : ℝ} (hκ : 0 < κ) (hMargin : κ ≤ 1-rgCoefficient*g^2*T)
    (hD : 0 ≤ D) (hJ : 0 ≤ J) (hc : 0 < c) (hP₁ : 0 ≤ P₁) :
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
    (∀ i ≤ n, ∀ s ∈ Icc (time i) (next i), ‖E i s‖ ≤ P₀+P₁*Real.exp (-s)) →
    (∀ i < n, ‖j (i+1) (time (i+1))-j i (time (i+1))‖ ≤ S₀) →
    ‖j n T-((1-rgCoefficient*g^2*T)^(-(1/4:ℝ)):ℝ)‖ ≤ κ^(-(1/4:ℝ))*
      (‖j 0 0-1‖+(P₀*T+P₁)+(n:ℝ)*S₀+2*heatContractionConstant*D*J*T) := by
  intro μ U b j E next hGap hCov hBound hE hJump
  have h := physicalMarkedClockPath_reference_partial_le hm hr ht U₀ n Q time hMon hZero hnT
    hκ hMargin hD hJ hc hGap hCov hBound
  have hI (i : ℕ) (hi : i≤n) : IntervalIntegrable (E i) volume (time i) (next i) := by
    letI : IsProbabilityMeasure (μ i) := physicalScreeningProductLaw_isProbabilityMeasure P L (Q i)
    have hIt : time i ≤ next i := by
      rcases hi.lt_or_eq with hi' | hi'
      · simpa only [next,if_neg hi'.ne] using hMon (Nat.le_succ i)
      · subst i
        simpa only [next,if_pos rfl] using hnT
    obtain ⟨D₀,hD₀,hLocal⟩ := (U i).exists_local_marked_logScale_bounds hm hr hc (hGap i hi)
    exact (physicalMarkedClockResidual_closedInterval (μ i) hm hr ht hIt
      (U i).bound_nonneg hD₀ (U i).operator (U i).operator_norm_le (U i).operator_measurable hLocal).2.2.1
  have hE' := sum_intervalIntegral_norm_le_of_exp_envelope_partial n hMon hZero hnT hP₁ E hI hE
  have hJump' : (∑ i ∈ Finset.range n, ‖j (i+1) (time (i+1))-j i (time (i+1))‖) ≤ (n:ℝ)*S₀ := by
    have hS := Finset.sum_le_sum (fun i hi => hJump i (Finset.mem_range.mp hi))
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hS
    exact hS
  exact h.trans (mul_le_mul_of_nonneg_left
    (add_le_add_right (add_le_add (add_le_add_left hE' _) hJump') _) (Real.rpow_nonneg hκ.le _))

end FixedMass
