import FixedMass.PhysicalMarkedMixedClockPrefix
import FixedMass.PhysicalMarkedMixedInitialClock
import FixedMass.PhysicalMarkedSourceEnvelope

/-! The mixed marked defect receives its initial transport, clock
forcing and screening jumps on every reached prefix. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass ENNReal Classical InnerProductSpace Interval

noncomputable section
namespace FixedMass

local instance physicalMarkedMixedClockControlUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 4800000 in
theorem exists_physicalMarkedMixedDefect_clock_control {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m δ α A B c M J : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hα' : α ≤ 1/4) (hA : 0 ≤ A) (hB : 16 ≤ B)
    (hc : 0 < c) (hM : 0 ≤ M) (hJ : 0 ≤ J) (N : ℕ) :
    ∃ C Cj L₀ : ℝ, 0 ≤ C ∧ 0 ≤ Cj ∧ 1 ≤ L₀ ∧
      ∀ (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
        {r₀ ε Bclamp L : ℝ} (hr₀ : 0 < r₀) (hε : 0 < ε) (hBclamp : 0 ≤ Bclamp),
      L₀ ≤ L → ∀ (strength counterterm : ℝ) (n : ℕ)
      (Q : (l : ℕ) → Fin l → ScreeningRadius) (time : ℕ → ℝ)
      (hTime : Monotone time) {T : ℝ}, time 0=0 → time n ≤ T →
      ∀ {D₀ D₁ I B₀ : ℝ}, 0 ≤ D₀ → 0 ≤ D₁ → 0 ≤ I → 0 ≤ B₀ →
      let r (s : ℝ) := r₀*Real.exp s
      let R := r T
      let hr (s : ℝ) := mul_pos hr₀ (Real.exp_pos s)
      let ht (s : ℝ) := mul_pos hα (cutoffTime_pos hr₀ s)
      let init := clampedScreeningInitial hBclamp strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let U (i : ℕ) := physicalScreeningValidOnProduct hm init (Q i)
      let raw (i : ℕ) := physicalScreeningOnProduct m hm init (Q i)
      let μ (i : ℕ) := physicalScreeningProductLaw P L (Q i)
      let V (i : ℕ) := ordinaryEffectivePath hm r₀ (U i).operator
      let J₀ (i : ℕ) (s : ℝ) := effectiveMarked (cutoffGreenLog m hm r₀ s) ∘ (U i).operator
      let b (i : ℕ) (s : ℝ) := physicalArityFullMass (μ i) (ht s) (V i s) 2
      let j (i : ℕ) := physicalMarkedClockMass (μ i) (r₀ := r₀) hm (U i).operator
      let dj (i : ℕ) := physicalMarkedClockMassDerivative (μ i) hm hr₀ (U i).operator
      let E (i : ℕ) (s : ℝ) := physicalMarkedMixedClockDefect (r₀ := r₀) (μ i) hm (ht s) (U i).operator s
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
      (∀ i < n, ∀ {θ : ℝ} (hθ : 0 < θ),
        ‖physicalArityFullMass (μ i) hθ (ordinaryEffectivePath hm r₀ (raw i).operator (time (i+1))) 2‖ ≤ M) →
      (∀ i < n, ‖j (i+1) (time (i+1))‖ ≤ J) →
      (∀ {θ : ℝ} (hθ : 0 < θ), ‖physicalArityFullMass (μ 0) hθ (V 0 0) 2‖*‖j 0 0‖ ≤ B₀) →
      physicalMarkedArityProfile (μ 0) (mul_pos hα (sq_pos_of_pos (hr 0))) (V 0 0) (J₀ 0 0) (r 0) 8 2 ≤
        ENNReal.ofReal I →
      (∀ i ≤ n, ∀ s ∈ Ioo (time i) (next i), ∀ {θ : ℝ} (hθ : 0 < θ), ∃ X : ℝ, 0 ≤ X ∧
        physicalMarkedMixedRemainderBudget (μ i) (ht s) (r := r s) (V i s) (J₀ i s) ≤ ENNReal.ofReal X ∧
        X+(m*(r s)^2*‖b i s‖*‖j i s‖+
          ‖∫ x : Fin 2 × Bool → UnitTorus,physicalFrozenCumulantGenerator (μ i) hm hr₀ hθ (U i).operator x s‖*‖j i s‖+
          ‖b i s‖*‖dj i s‖) ≤ D₀+D₁*Real.exp (-s)) →
      ∀ i ≤ n, ∀ s ∈ Icc (time i) (next i),
        scaledCumulantNorm (-2) (r s) (E i s) ≤ C*(D₀+(D₁+I+B₀)*Real.exp (-s))+(n:ℝ)*(Cj*L⁻¹^N) := by
  obtain ⟨C₀,hC₀,hInit⟩ := exists_physicalMarkedMixedDefect_clockStart_le hα
  obtain ⟨C₁,Cj,L₀,hC₁,hCj,hL₀,hFlow⟩ := exists_physicalMarkedMixedDefect_clockPrefix_le (P := P)
    hm hδ hα hα' hA hB hc hM hJ N
  let C := max C₀ C₁
  have hC : 0 ≤ C := hC₀.trans (le_max_left _ _)
  refine ⟨C,Cj,L₀,hC,hCj,hL₀,?_⟩
  intro φ W r₀ ε Bclamp L hr₀ hε hCl hL strength counterterm n Q time hTime T hZero hT
    D₀ D₁ I B₀ hD₀ hD₁ hI hB₀ r R hr ht init U raw μ V J₀ b j dj E next lastStep
    hR hPrefix hRadius hRatio hPost hGeom hRare hMass hMarked hBInit hIInit hBudget i hi s hs
  have hMon : Monotone r := fun _ _ hab => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hab) hr₀.le
  have hNext (k : ℕ) (hk : k≤n) : next k ≤ T := by
    rcases hk.lt_or_eq with hk' | hk'
    · exact (if_neg hk'.ne).le.trans ((hTime (Nat.succ_le_of_lt hk')).trans hT)
    · subst k
      exact (if_pos rfl).le
  have hs₀ : 0 ≤ s := (hZero ▸ hTime (Nat.zero_le i)).trans hs.1
  have hrS : r 0 ≤ r s := hMon hs₀
  let next' (k : ℕ) := if k=i then s else time (k+1)
  have hLess (k : ℕ) (hk : k ≤ i) : next' k ≤ next k := by
    rcases hk.lt_or_eq with hk' | hk'
    · rw [show next' k = time (k+1) from if_neg hk'.ne,show next k = time (k+1) from if_neg (hk'.trans_le hi).ne]
    · subst k
      exact (if_pos rfl).le.trans hs.2
  let D (u : ℝ) := D₀+D₁*Real.exp (-u)
  have hCont : Continuous D := by dsimp only [D]; fun_prop
  let hS := mul_pos hα (sq_pos_of_pos (hr s))
  let F (k : ℕ) := physicalMarkedMixedClockDefect (r₀ := r₀) (μ k) hm hS (U k).operator
  have hGap₀ (ω) : physicalScreeningGapAt m hm (hr 0) δ ((U 0).operator ω) := by
    have h := hPost 0 (Nat.zero_le n) ω
    rw [hZero] at h
    exact fun f => (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith only [hδ])
      (sq_nonneg _)) (sq_nonneg _)).trans (h f)
  have hInit' := hInit φ W hm hr₀ hε hCl hδ strength counterterm L (Q 0) 0 hrS hI hGap₀ hIInit
  have hExp : (r 0/r s)^2 ≤ Real.exp (-s) := by
    have hEq : r 0/r s = Real.exp (-s) := by
      dsimp only [r]
      rw [Real.exp_zero,mul_one,Real.exp_neg,div_mul_eq_div_div,div_self hr₀.ne',one_div]
    rw [hEq,← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (by push_cast; linarith only [hs₀])
  have hFin : scaledCumulantNorm (-2) (r s) (F 0 (time 0)) ≤ C₀*Real.exp (-s)*(I+B₀) := by
    rw [hZero]
    refine hInit'.trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left hExp hC₀) (add_le_add_left (hBInit hS) _) (by positivity) (by positivity)
  have hF := hFlow φ W hr₀ hε hCl hL strength counterterm i Q time hTime hs.1 D
    ((hMon (hs.2.trans (hNext i hi))).trans hR) (fun k hk => hPrefix k (hk.trans_le hi))
    (fun k hk => hRadius k (hk.trans_le hi))
    (fun k hk => (pow_le_pow_left₀ (hr _).le (hMon (hLess k hk)) 2).trans (hRatio k (hk.trans hi)))
    (fun k hk => hPost k (hk.trans hi)) (fun k hk => hGeom k (hk.trans_le hi))
    (fun k hk => hRare k (hk.trans_le hi)) (fun k hk => hMass k (hk.trans_le hi) hS)
    (fun k hk => hMarked k (hk.trans_le hi)) hCont
    (fun k hk u hu => hBudget k (hk.trans hi) u ⟨hu.1,hu.2.trans_le (hLess k hk)⟩ hS)
  have hτ : cutoffTime r₀ s = (r s)^2 := cutoffTime_eq_logRadius_sq _ _
  have hHeat {v w : ℝ} (hv : 0 < v) (hw : 0 < w) (h : v=w) :
      physicalMarkedMixedClockDefect (r₀ := r₀) (μ i) hm hv (U i).operator s =
        physicalMarkedMixedClockDefect (r₀ := r₀) (μ i) hm hw (U i).operator s := by subst w; rfl
  change scaledCumulantNorm (-2) (r s) (physicalMarkedMixedClockDefect (r₀ := r₀) (μ i) hm (ht s) (U i).operator s) ≤ _
  rw [hHeat (ht s) hS (congrArg (α*·) hτ)]
  refine hF.trans ?_
  have hNum := integral_clock_exp_affine_le hs₀ hD₀ hD₁
  have hNum' : C₁*(∫ u in (time 0)..s,Real.exp (-2*(s-u))*D u) ≤ C₁*(D₀/2+D₁*Real.exp (-s)) := by
    rw [hZero]
    exact mul_le_mul_of_nonneg_left hNum hC₁
  have hC₁C : C₁ ≤ C := le_max_right _ _
  have hC₀C : C₀ ≤ C := le_max_left _ _
  have hCL : (i:ℝ)*(Cj*L⁻¹^N) ≤ (n:ℝ)*(Cj*L⁻¹^N) := by
    have hLp : 0 ≤ L := zero_le_one.trans (hL₀.trans hL)
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) (by positivity)
  have hG₀ := hFin.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₀C (Real.exp_nonneg _))
    (add_nonneg hI hB₀))
  have hG₁ := hNum'.trans (mul_le_mul_of_nonneg_right hC₁C (show 0 ≤ D₀/2+D₁*Real.exp (-s) by positivity))
  change scaledCumulantNorm (-2) (r s) (F 0 (time 0))+
    C₁*(∫ u in (time 0)..s,Real.exp (-2*(s-u))*D u)+(i:ℝ)*(Cj*L⁻¹^N) ≤ _
  linarith only [hG₀,hG₁,hCL,mul_nonneg hC hD₀]

end FixedMass
