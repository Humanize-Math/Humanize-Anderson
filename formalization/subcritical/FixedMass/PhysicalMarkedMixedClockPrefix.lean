import FixedMass.PhysicalMarkedMixedScheduleJump
import FixedMass.PhysicalMarkedMixedValidInterval
import FixedMass.CumulantRealClockPrefix
import FixedMass.PhysicalMarkedClockPrefixGap

/-! Weighted mixed marked defect along the actual finite prefix,
including the last partial interval and every screening jump. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass ENNReal Classical InnerProductSpace Interval BigOperators

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 3200000 in
theorem exists_physicalMarkedMixedDefect_clockPrefix_le {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m δ α A B c M J : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hα' : α ≤ 1/4) (hA : 0 ≤ A) (hB : 16 ≤ B)
    (hc : 0 < c) (hM : 0 ≤ M) (hJ : 0 ≤ J) (N : ℕ) :
    ∃ C Cj L₀ : ℝ, 0 ≤ C ∧ 0 ≤ Cj ∧ 1 ≤ L₀ ∧
      ∀ (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
        {r₀ ε Bclamp L : ℝ} (hr₀ : 0 < r₀) (hε : 0 < ε) (hBclamp : 0 ≤ Bclamp),
      L₀ ≤ L → ∀ (strength counterterm : ℝ) (n : ℕ)
      (Q : (l : ℕ) → Fin l → ScreeningRadius) (time : ℕ → ℝ)
      (hTime : Monotone time) {T : ℝ}, time n ≤ T → ∀ D : ℝ → ℝ,
      let r (s : ℝ) := r₀*Real.exp s
      let R := r T
      let hr (s : ℝ) := mul_pos hr₀ (Real.exp_pos s)
      let ht (s : ℝ) := mul_pos hα (cutoffTime_pos hr₀ s)
      let hT := mul_pos hα (sq_pos_of_pos (hr T))
      let U₀ := clampedScreeningInitial hBclamp strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let U (i : ℕ) := physicalScreeningValidOnProduct hm U₀ (Q i)
      let raw (i : ℕ) := physicalScreeningOnProduct m hm U₀ (Q i)
      let μ (i : ℕ) := physicalScreeningProductLaw P L (Q i)
      let V (i : ℕ) := ordinaryEffectivePath hm r₀ (U i).operator
      let J₀ (i : ℕ) (s : ℝ) ω := effectiveMarked (cutoffGreenLog m hm r₀ s) ((U i).operator ω)
      let b (i : ℕ) (s : ℝ) := physicalArityFullMass (μ i) (ht s) (V i s) 2
      let j (i : ℕ) := physicalMarkedClockMass (μ i) (r₀ := r₀) hm (U i).operator
      let db (i : ℕ) (s : ℝ) := ∫ x : Fin 2 × Bool → UnitTorus,
        physicalFrozenCumulantGenerator (μ i) hm hr₀ hT (U i).operator x s
      let dj (i : ℕ) := physicalMarkedClockMassDerivative (μ i) hm hr₀ (U i).operator
      let E (i : ℕ) := physicalMarkedMixedClockDefect (r₀ := r₀) (μ i) hm hT (U i).operator
      let next (i : ℕ) := if i=n then T else time (i+1)
      let lastStep (i : ℕ) := Q (i+1) (Fin.last i)
      R ≤ 1/2 →
      (∀ i < n, Q (i+1) ∘ Fin.castSucc = Q i) →
      (∀ i < n, (lastStep i).radius = r (time (i+1))) →
      (∀ i ≤ n, (r (next i))^2 ≤ (1+δ/2)*(r (time i))^2) →
      (∀ i ≤ n, ∀ ω, physicalScreeningGapAt m hm (hr (time i)) (3*δ) ((U i).operator ω)) →
      (∀ i < n, 2*Real.pi*(lastStep i).radius ≤ 1 ∧ 4*(α*(lastStep i).radius^2) ≤ 1 ∧
        (lastStep i).width = B*(lastStep i).radius ∧ (lastStep i).width ≤ 8 ∧ 0 < (lastStep i).delta ∧
        screeningScheduleInputReach (Q (i+1))+ε*φ.radius ≤ A*(lastStep i).radius) →
      (∀ i < n, (μ i) {p | screeningEnergy m hm (lastStep i) (raw i) p 0 < 5*(lastStep i).delta} ≤
        ENNReal.ofReal (Real.exp (-(c*L)))) →
      (∀ i < n, ‖physicalArityFullMass (μ i) hT (ordinaryEffectivePath hm r₀ (raw i).operator (time (i+1))) 2‖ ≤ M) →
      (∀ i < n, ‖j (i+1) (time (i+1))‖ ≤ J) →
      Continuous D →
      (∀ i ≤ n, ∀ s ∈ Ioo (time i) (next i), ∃ X : ℝ, 0 ≤ X ∧
        physicalMarkedMixedRemainderBudget (μ i) (ht s) (r := r s) (V i s) (J₀ i s) ≤ ENNReal.ofReal X ∧
        X+(m*(r s)^2*‖b i s‖*‖j i s‖+‖db i s‖*‖j i s‖+‖b i s‖*‖dj i s‖) ≤ D s) →
      scaledCumulantNorm (-2) R (E n T) ≤ scaledCumulantNorm (-2) R (E 0 (time 0))+
        C*(∫ s in (time 0)..T,Real.exp (-2*(T-s))*D s)+(n:ℝ)*(Cj*L⁻¹^N) := by
  obtain ⟨C,hC,hFlow⟩ := exists_validMarkedMixedDefectInterval_le hα hα'
  obtain ⟨Cj,L₀,hCj,hL₀,hJump⟩ := exists_physicalMarkedMixedDefectPrefixJump_le (P := P)
    hm hδ hα hA hB hc hM hJ N
  refine ⟨C,Cj,L₀,hC,hCj,hL₀,?_⟩
  intro φ W r₀ ε Bclamp L hr₀ hε hBclamp hL strength counterterm n Q time hTime T hnT D
    r R hr ht hT U₀ U raw μ V J₀ b j db dj E next lastStep hR hPrefix hRadius hRatio hPost hGeom hRare
    hMass hMarked hD hBudget
  have hrT : 0 < R := hr T
  have hNext (i : ℕ) (hi : i<n) : next i = time (i+1) := if_neg hi.ne
  have hBefore (i : ℕ) (hi : i≤n) : time i ≤ next i := by
    rcases hi.lt_or_eq with hi' | hi'
    · rw [hNext i hi']
      exact hTime (Nat.le_succ i)
    · subst i
      simpa only [next,if_pos rfl] using hnT
  have hAfter (i : ℕ) (hi : i≤n) : next i ≤ T := by
    rcases hi.lt_or_eq with hi' | hi'
    · rw [hNext i hi']
      exact (hTime (Nat.succ_le_of_lt hi')).trans hnT
    · subst i
      simp only [next,if_pos rfl,le_refl]
  let d := δ/R^2
  have hd : 0 < d := div_pos hδ (sq_pos_of_pos hrT)
  have hForm (i : ℕ) (hi : i≤n) (s : ℝ) (hs : s ∈ Icc (time i) (next i)) (ω) (f : UnitTorusDomain) :
      d*‖(f : UnitTorusL2)‖^2 ≤
        (⟪(f : UnitTorusL2),screenedOperator m (cutoffTime r₀ s) hm (cutoffTime_pos hr₀ s) ((U i).operator ω) f⟫_ℂ).re :=
    physicalScreeningGapAt_clockPrefix_form_lower hm hr₀ hδ (U i) (hAfter i hi) (hRatio i hi)
      (hPost i hi) s hs ω f
  have hI (i : ℕ) (hi : i≤n) (s : ℝ) (hs : s ∈ Icc (time i) (next i)) : Integrable (E i s) := by
    letI : IsProbabilityMeasure (μ i) := physicalScreeningProductLaw_isProbabilityMeasure P L (Q i)
    obtain ⟨D₀,hD₀,hLocal⟩ := (U i).exists_local_marked_logScale_bounds hm hr₀ hd (hForm i hi)
    obtain ⟨η,hη,hUnit,hV,hJ,_⟩ := hLocal s hs
    have hs' : s ∈ Metric.ball s η := Metric.mem_ball_self hη
    exact integrable_physicalMarkedMixedClockDefect_of_bounded (μ i) hm hr₀ hT
      (U i).bound_nonneg hD₀ (U i).operator (U i).operator_norm_le (U i).operator_measurable
      (hUnit s hs') (hV s hs') (hJ s hs')
  let Q₀ (s : ℝ) := Real.exp (-2*(T-s))*D s
  have hQ₀ : Continuous Q₀ := ((by fun_prop : Continuous (fun s : ℝ => Real.exp (-2*(T-s)))).mul hD)
  have hQ (i : ℕ) (hi : i≤n) :
      scaledCumulantNorm (-2) R (E i (next i)) ≤
        scaledCumulantNorm (-2) R (E i (time i))+(∫ s in (time i)..(next i), C*Q₀ s) := by
    have hBefore' := hBefore i hi
    have hAfter' := hAfter i hi
    have hD₀ : IntegrableOn D (Ioc (time i) (next i)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hBefore').mp (hD.intervalIntegrable _ _)
    have h := hFlow φ W hm hr₀ hε hBclamp strength counterterm L (Q i) hBefore' hAfter' hd D
      (hR.trans (by norm_num)) (hForm i hi) hD₀ (hBudget i hi)
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le hBefore']
    exact h
  have hJ' (i : ℕ) (hi : i<n) : scaledCumulantNorm (-2) R (fun z =>
      E (i+1) (time (i+1)) z-E i (time (i+1)) z) ≤ Cj*L⁻¹^N := by
    have hB := hRatio i hi.le
    rw [hNext i hi] at hB
    have hJV : ‖physicalMarkedClockMass (μ (i+1)) (r₀ := r₀) hm (raw (i+1)).operator (time (i+1))‖ ≤ J := by
      rw [← physicalMarkedClockMass_valid_eq_raw hm L U₀ (Q (i+1)) (time (i+1))]
      exact hMarked i hi
    exact (hJump φ W hr₀ hε hBclamp hL strength counterterm i Q time (hTime (Nat.le_succ i))
      ((hTime (Nat.succ_le_of_lt hi)).trans hnT) hR (hPrefix i hi) (hRadius i hi) hB
      (hPost i hi.le) (hPost (i+1) (Nat.succ_le_of_lt hi)) (hGeom i hi) (hRare i hi) (hMass i hi) hJV).1
  have hMain := scaledCumulantClockPrefix_le hrT (-2) time hTime hnT (fun s => C*Q₀ s) (fun _ => Cj*L⁻¹^N)
    (fun i z => E i (time (i+1)) z) (fun i z => E i (time i) z) (E n T)
    ((continuous_const.mul hQ₀).intervalIntegrable _ _)
    (fun i hi => ⟨hI i hi.le _ (by rw [hNext i hi]; exact ⟨hTime (Nat.le_succ i),le_rfl⟩),
      hI (i+1) (Nat.succ_le_of_lt hi) _ ⟨le_rfl,hBefore (i+1) (Nat.succ_le_of_lt hi)⟩⟩)
    (fun i hi => by simpa only [hNext i hi] using hQ i hi.le) hJ'
    (by simpa only [next,if_pos rfl] using hQ n le_rfl)
  rw [intervalIntegral.integral_const_mul,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hMain
  exact hMain

end FixedMass
