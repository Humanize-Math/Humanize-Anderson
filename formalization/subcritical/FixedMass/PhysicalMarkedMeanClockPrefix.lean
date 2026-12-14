import FixedMass.PhysicalMarkedMeanValidInterval
import FixedMass.PhysicalMarkedMeanScheduleJump
import FixedMass.PhysicalMarkedClockPrefixGap
import FixedMass.PhysicalMarkedMeanClock

/-! Projected marked mean accumulated along the actual finite prefix. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass ENNReal Classical InnerProductSpace Interval BigOperators

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2600000 in
theorem exists_validProjectedMarkedMean_clockPrefix_le {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m δ α A B c : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hα' : α ≤ 1/4) (hA : 0 ≤ A) (hB : 16 ≤ B)
    (hc : 0 < c) (N : ℕ) :
    ∃ C Cj L₀ : ℝ, 0 ≤ C ∧ 0 ≤ Cj ∧ 1 ≤ L₀ ∧
      ∀ (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
        {r₀ ε Bclamp L : ℝ} (hr₀ : 0 < r₀) (hε : 0 < ε) (hBclamp : 0 ≤ Bclamp),
      L₀ ≤ L → ∀ (strength counterterm : ℝ) (n : ℕ)
      (Q : (l : ℕ) → Fin l → ScreeningRadius) (time : ℕ → ℝ)
      (hTime : Monotone time) {T : ℝ}, time n ≤ T → ∀ X : ℝ, 0 ≤ X →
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
      let J (i : ℕ) (s : ℝ) ω := effectiveMarked (cutoffGreenLog m hm r₀ s) ((U i).operator ω)
      let Mean (i : ℕ) (s : ℝ) (F : (Ω × (Fin i → UnitTorusCandidate)) → UnitTorusOperator)
        (z : UnitTorus × UnitTorus) := ∫ ω,physicalHeatSmoothedKernel (ht s) (F ω) z ∂μ i
      let Pair (i : ℕ) (s : ℝ) (F G : (Ω × (Fin i → UnitTorusCandidate)) → UnitTorusOperator) :=
        physicalRelativeCumulant (μ i) (ht s) (![F,G] : Fin 2 → _) coarseCovarianceOrder
      let F (i : ℕ) (s : ℝ) := physicalRelativeCumulant (μ i) hT (fun _ : Fin 1 => J i s) physicalMeanEndpointOrder
      let next (i : ℕ) := if i=n then T else time (i+1)
      let lastStep (i : ℕ) := Q (i+1) (Fin.last i)
      let norm (E : (Fin 1 → UnitTorus) → ℂ) := scaledCumulantNorm 0 R (removeCumulantDiagonal (α*R^2) E)
      R ≤ 1 →
      (∀ i < n, Q (i+1) ∘ Fin.castSucc = Q i) →
      (∀ i < n, (lastStep i).radius = r (time (i+1))) →
      (∀ i ≤ n, (r (next i))^2 ≤ (1+δ/2)*(r (time i))^2) →
      (∀ i ≤ n, ∀ ω, physicalScreeningGapAt m hm (hr (time i)) (3*δ) ((U i).operator ω)) →
      (∀ i < n, 2*Real.pi*(lastStep i).radius ≤ 1 ∧ 4*(α*(lastStep i).radius^2) ≤ 1 ∧
        (lastStep i).width = B*(lastStep i).radius ∧ (lastStep i).width ≤ 8 ∧ 0 < (lastStep i).delta ∧
        screeningScheduleInputReach (Q (i+1))+ε*φ.radius ≤ A*(lastStep i).radius) →
      (∀ i < n, (μ i) {p | screeningEnergy m hm (lastStep i) (raw i) p 0 < 5*(lastStep i).delta} ≤
        ENNReal.ofReal (Real.exp (-(c*L)))) →
      (∀ i ≤ n, ∀ s ∈ Ioo (time i) (next i), scaledCumulantNorm (-2) (r s) (Pair i s (J i s) (V i s))+
        scaledCumulantNorm (-2) (r s) (Pair i s (V i s) (J i s))+
        2*scaledCumulantNorm 0 (r s) (meanRelativeKernel (Mean i s (J i s)))*
          ordinaryCumulantNorm 1 (r s) (meanRelativeKernel (Mean i s (V i s))) ≤ X) →
      norm (F n T) ≤ norm (F 0 (time 0))+C*X/2+(n:ℝ)*(Cj*L⁻¹^N) := by
  obtain ⟨C,hC,hFlow⟩ := exists_validProjectedMarkedMeanInterval_le hα hα'
  obtain ⟨Cj,L₀,hCj,hL₀,hJump⟩ := exists_validProjectedMarkedMeanPrefixJump_le (P := P)
    hm hδ hα hA hB hc N
  refine ⟨C,Cj,L₀,hC,hCj,hL₀,?_⟩
  intro φ W r₀ ε Bclamp L hr₀ hε hBclamp hL strength counterterm n Q time hTime T hnT X hX
    r R hr ht hT U₀ U raw μ V J Mean Pair F next lastStep norm hR hPrefix hRadius hRatio hPost hGeom hRare hBound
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
  have hI (i : ℕ) (hi : i≤n) (s : ℝ) (hs : s ∈ Icc (time i) (next i)) : Integrable (F i s) := by
    letI : IsProbabilityMeasure (μ i) := physicalScreeningProductLaw_isProbabilityMeasure P L (Q i)
    obtain ⟨D,hD,hLocal⟩ := (U i).exists_local_marked_logScale_bounds hm hr₀ hd (hForm i hi)
    obtain ⟨η,hη,_,_,hJ,_⟩ := hLocal s hs
    have hs' : s ∈ Metric.ball s η := Metric.mem_ball_self hη
    have hMeas (f : UnitTorusL2) : Measurable (fun ω => J i s ω f) := by
      change Measurable (fun ω => effectiveMarked (cutoffGreenLog m hm r₀ s) ((U i).operator ω) f)
      rw [cutoffGreenLog,cutoffGreenPath_of_pos hm (cutoffTime_pos hr₀ s)]
      exact ((U i).measurable_effectiveAction m (cutoffTime r₀ s) hm (cutoffTime_pos hr₀ s) f).snd.fst
    obtain ⟨hF,B₀,hB₀⟩ := physicalRelativeCumulant_measurable_bounded (μ i) hT hD (fun _ : Fin 1 => J i s)
      physicalMeanEndpointOrder (fun _ => hMeas) (fun _ => hJ s hs')
    exact (integrable_const B₀).mono' hF.aestronglyMeasurable (.of_forall hB₀)
  let D (s : ℝ) := (C*X)*Real.exp (-2*(T-s))
  have hStep (i : ℕ) (hi : i≤n) :
      norm (F i (next i)) ≤ norm (F i (time i))+(∫ s in (time i)..(next i),D s) := by
    have hBefore' := hBefore i hi
    have hAfter' := hAfter i hi
    have hX₀ : IntegrableOn (fun _ : ℝ => X) (Ioc (time i) (next i)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hBefore').mp intervalIntegrable_const
    have h := hFlow φ W hm hr₀ hε hBclamp strength counterterm L (Q i) hBefore' hAfter' hd (fun _ => X)
      hR (hForm i hi) hX₀ (hBound i hi)
    have hD₀ : (∫ s in (time i)..(next i),D s) =
        C*(∫ s in Ioc (time i) (next i),Real.exp (-2*(T-s))*X) := by
      rw [intervalIntegral.integral_of_le hBefore']
      have hD₁ : D = fun s => C*(Real.exp (-2*(T-s))*X) := by
        funext s
        dsimp only [D]
        ring
      rw [hD₁,integral_const_mul]
    rw [hD₀]
    exact h
  have hJ' (i : ℕ) (hi : i<n) : norm (fun z => F (i+1) (time (i+1)) z-F i (time (i+1)) z) ≤ Cj*L⁻¹^N := by
    have hB := hRatio i hi.le
    rw [hNext i hi] at hB
    exact hJump φ W hr₀ hε hBclamp hL strength counterterm i Q time (hTime (Nat.le_succ i))
      ((hTime (Nat.succ_le_of_lt hi)).trans hnT) hR (hPrefix i hi) (hRadius i hi) hB
      (hPost i hi.le) (hPost (i+1) (Nat.succ_le_of_lt hi)) (hGeom i hi) (hRare i hi)
      (hI i hi.le _ (by rw [hNext i hi]; exact ⟨hTime (Nat.le_succ i),le_rfl⟩))
      (hI (i+1) (Nat.succ_le_of_lt hi) _ ⟨le_rfl,hBefore (i+1) (Nat.succ_le_of_lt hi)⟩)
  have hMain := markedProjectedMean_clock_constantEnvelope_le hrT hT time hTime hnT (mul_nonneg hC hX)
    (fun _ => Cj*L⁻¹^N) (fun i => F i (time (i+1))) (fun i => F i (time i)) (F n T)
    (fun i hi => ⟨hI i hi.le _ (by rw [hNext i hi]; exact ⟨hTime (Nat.le_succ i),le_rfl⟩),
      hI (i+1) (Nat.succ_le_of_lt hi) _ ⟨le_rfl,hBefore (i+1) (Nat.succ_le_of_lt hi)⟩⟩)
    (fun i hi => by simpa only [hNext i hi] using hStep i hi.le) hJ'
    (by simpa only [next,if_pos rfl] using hStep n le_rfl)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hMain
  exact hMain

end FixedMass
