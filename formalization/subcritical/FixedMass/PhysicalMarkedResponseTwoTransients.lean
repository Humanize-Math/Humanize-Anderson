import FixedMass.PhysicalMarkedClockPathEnvelope

/-! The two boundary transients in the marked response, including the
terminal boundary term from solving the ordinary mean backwards. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass Classical InnerProductSpace Interval BigOperators

noncomputable section
namespace FixedMass

local instance physicalMarkedTwoTransientsUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000 in
theorem sum_intervalIntegral_norm_le_of_transients_partial (n : ℕ) {time : ℕ → ℝ} {T : ℝ}
    (hMon : Monotone time) (hZero : time 0=0) (hnT : time n ≤ T) {U V W : ℝ}
    (hV : 0 ≤ V) (hW : 0 ≤ W) (E : ℕ → ℝ → ℂ) :
    let next (i : ℕ) := if i=n then T else time (i+1)
    (∀ i ≤ n, IntervalIntegrable (E i) volume (time i) (next i)) →
    (∀ i ≤ n, ∀ s ∈ Ioo (time i) (next i), ‖E i s‖ ≤ U+V*Real.exp (-s)+W*Real.exp (-(T-s))) →
    (∑ i ∈ Finset.range n, ∫ s in (time i)..(time (i+1)),‖E i s‖)+
      (∫ s in (time n)..T,‖E n s‖) ≤ U*T+V+W := by
  intro next hI hBound
  let F (s : ℝ) := U+V*Real.exp (-s)+W*Real.exp (-(T-s))
  have hF : Continuous F := by dsimp only [F]; fun_prop
  have hEach (i : ℕ) (hi : i<n) :
      (∫ s in (time i)..(time (i+1)),‖E i s‖) ≤ ∫ s in (time i)..(time (i+1)),F s := by
    have hNext : next i = time (i+1) := if_neg hi.ne
    have h₀ := hI i hi.le
    have h₁ := hBound i hi.le
    rw [hNext] at h₀ h₁
    exact intervalIntegral.integral_mono_on_of_le_Ioo (hMon (Nat.le_succ i)) h₀.norm (hF.intervalIntegrable _ _) h₁
  have hLast : (∫ s in (time n)..T,‖E n s‖) ≤ ∫ s in (time n)..T,F s := by
    have hNext : next n = T := if_pos rfl
    have h₀ := hI n le_rfl
    have h₁ := hBound n le_rfl
    rw [hNext] at h₀ h₁
    exact intervalIntegral.integral_mono_on_of_le_Ioo hnT h₀.norm (hF.intervalIntegrable _ _) h₁
  have hSum (k : ℕ) : (∑ i ∈ Finset.range k, ∫ s in (time i)..(time (i+1)),F s) =
      ∫ s in (time 0)..(time k), F s := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ,ih,intervalIntegral.integral_add_adjacent_intervals
        (hF.intervalIntegrable (time 0) (time k)) (hF.intervalIntegrable (time k) (time (k+1)))]
  have hAnti (s : ℝ) : HasDerivAt (fun u : ℝ => U*u-V*Real.exp (-u)+W*Real.exp (-(T-u))) (F s) s := by
    have h₀ := ((hasDerivAt_id s).const_mul U).sub ((((hasDerivAt_id s).neg).exp).const_mul V)
    have h₁ := (((((hasDerivAt_const s T).sub (hasDerivAt_id s)).neg).exp).const_mul W)
    convert h₀.add h₁ using 1 <;> simp only [F,id_eq] <;> ring
  refine (add_le_add (Finset.sum_le_sum (fun i hi => hEach i (Finset.mem_range.mp hi))) hLast).trans ?_
  rw [hSum,intervalIntegral.integral_add_adjacent_intervals (hF.intervalIntegrable _ _)
    (hF.intervalIntegrable _ _),intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hAnti s) (hF.intervalIntegrable _ _),hZero]
  simp only [mul_zero,neg_zero,Real.exp_zero,mul_one,zero_sub,sub_self,sub_zero]
  have hExp₀ := mul_nonneg hV (Real.exp_nonneg (-T))
  have hExp₁ := mul_nonneg hW (Real.exp_nonneg (-T))
  linarith only [hExp₀,hExp₁]

set_option maxHeartbeats 1500000 in
theorem physicalMarkedClockPath_reference_from_transients_le {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m r₀ t L : ℝ}
    (hm : 0 < m) (hr : 0 < r₀) (ht : 0 < t) (U₀ : ScreeningPotentialSection Ω)
    (n : ℕ) (Q : (i : ℕ) → Fin i → ScreeningRadius) (time : ℕ → ℝ)
    (hMon : Monotone time) (hZero : time 0=0) {T : ℝ} (hnT : time n ≤ T)
    {g κ D J c P₀ P₁ P₂ S₀ : ℝ} (hκ : 0 < κ) (hMargin : κ ≤ 1-rgCoefficient*g^2*T)
    (hD : 0 ≤ D) (hJ : 0 ≤ J) (hc : 0 < c) (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) :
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
    (∀ i ≤ n, ∀ s ∈ Ioo (time i) (next i), ‖E i s‖ ≤ P₀+P₁*Real.exp (-s)+P₂*Real.exp (-(T-s))) →
    (∀ i < n, ‖j (i+1) (time (i+1))-j i (time (i+1))‖ ≤ S₀) →
    ‖j n T-((1-rgCoefficient*g^2*T)^(-(1/4:ℝ)):ℝ)‖ ≤ κ^(-(1/4:ℝ))*
      (‖j 0 0-1‖+(P₀*T+P₁+P₂)+(n:ℝ)*S₀+2*heatContractionConstant*D*J*T) := by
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
  have hE' := sum_intervalIntegral_norm_le_of_transients_partial n hMon hZero hnT hP₁ hP₂ E hI hE
  have hJump' : (∑ i ∈ Finset.range n, ‖j (i+1) (time (i+1))-j i (time (i+1))‖) ≤ (n:ℝ)*S₀ := by
    have hS := Finset.sum_le_sum (fun i hi => hJump i (Finset.mem_range.mp hi))
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hS
    exact hS
  exact h.trans (mul_le_mul_of_nonneg_left
    (add_le_add_right (add_le_add (add_le_add_left hE' _) hJump') _) (Real.rpow_nonneg hκ.le _))

end FixedMass
