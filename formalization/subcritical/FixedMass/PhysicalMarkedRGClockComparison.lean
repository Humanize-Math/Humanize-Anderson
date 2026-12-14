import FixedMass.PhysicalMarkedResponseTwoTransients
import FixedMass.PhysicalMarkedClockResidualReadout
import FixedMass.PhysicalMarkedClockInitial
import FixedMass.PhysicalMarkedMixedScheduleJump
import FixedMass.PhysicalArityClockFixedHeat
import FixedMass.PhysicalMarkedClockPrefixGap

/-! Comparison of the genuine marked zero mode to its reference on the
reached physical clock, using the mixed defect and mean cancellation. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass ENNReal Classical InnerProductSpace Interval

noncomputable section
namespace FixedMass

local instance physicalMarkedRGClockComparisonUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 5900000 in
theorem exists_physicalMarkedRG_reference_of_defects {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m δ α G B c M : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hα' : α ≤ 1/4) (hG : 0 ≤ G) (hB : 16 ≤ B)
    (hc : 0 < c) (hM : 0 ≤ M) (N : ℕ) :
    ∃ C Cj J₀ L₀ : ℝ, 0 ≤ C ∧ 0 ≤ Cj ∧ 0 ≤ J₀ ∧ 1 ≤ L₀ ∧
      (∀ {Ξ : Type} [MeasurableSpace Ξ] (μ : Measure Ξ) [IsProbabilityMeasure μ]
        {r₀ : ℝ} (hr₀ : 0 < r₀) (U : ScreeningPotentialSection Ξ) (s : ℝ),
        let r := r₀*Real.exp s
        let hr := mul_pos hr₀ (Real.exp_pos s)
        r ≤ 1 → 2*Real.pi*r ≤ 1 → 4*(α*r^2) ≤ 1 →
        (∀ᵐ ω ∂μ, physicalScreeningGapAt m hm hr δ (U.operator ω)) →
        ‖physicalMarkedClockMass μ (r₀ := r₀) hm U.operator s‖ ≤ J₀) ∧
      ∀ (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
        {r₀ ε Bclamp L : ℝ} (hr₀ : 0 < r₀) (hε : 0 < ε) (hBclamp : 0 ≤ Bclamp),
      L₀ ≤ L → ∀ (strength counterterm : ℝ) (n : ℕ)
      (Q : (l : ℕ) → Fin l → ScreeningRadius) (time : ℕ → ℝ)
      (hTime : Monotone time) {T : ℝ}, time 0=0 → time n ≤ T →
      ∀ {g κ D F₀ F₁ F₂ B₀ : ℝ}, 0 < κ → κ ≤ 1-rgCoefficient*g^2*T →
      0 ≤ D → 0 ≤ F₀ → 0 ≤ F₁ → 0 ≤ F₂ → 0 ≤ B₀ → B₀ ≤ M →
      let r (s : ℝ) := r₀*Real.exp s
      let R := r T
      let hr (s : ℝ) := mul_pos hr₀ (Real.exp_pos s)
      let ht (s : ℝ) := mul_pos hα (cutoffTime_pos hr₀ s)
      let hT := mul_pos hα (sq_pos_of_pos (hr T))
      let init := clampedScreeningInitial hBclamp strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let U (i : ℕ) := physicalScreeningValidOnProduct hm init (Q i)
      let raw (i : ℕ) := physicalScreeningOnProduct m hm init (Q i)
      let μ (i : ℕ) := physicalScreeningProductLaw P L (Q i)
      let Vraw (i : ℕ) := ordinaryEffectivePath hm r₀ (raw i).operator
      let h (i : ℕ) (s : ℝ) := ((r s)^2:ℝ)*physicalArityFullMass (μ i) hT (Vraw i s) 1+
        (heatContractionConstant:ℝ)*physicalArityFullMass (μ i) hT (Vraw i s) 2
      let b (i : ℕ) (s : ℝ) := physicalArityFullMass (μ i) hT (Vraw i s) 2
      let j (i : ℕ) := physicalMarkedClockMass (μ i) (r₀ := r₀) hm (U i).operator
      let E (i : ℕ) (s : ℝ) := physicalMarkedMixedClockDefect (r₀ := r₀) (μ i) hm (ht s) (U i).operator s
      let next (i : ℕ) := if i=n then T else time (i+1)
      let lastStep (i : ℕ) := Q (i+1) (Fin.last i)
      R ≤ 1/2 → 2*Real.pi*R ≤ 1 → 4*(α*R^2) ≤ 1 →
      (∀ i < n, Q (i+1) ∘ Fin.castSucc = Q i) →
      (∀ i < n, (lastStep i).radius = r (time (i+1))) →
      (∀ i ≤ n, (r (next i))^2 ≤ (1+δ/2)*(r (time i))^2) →
      (∀ i ≤ n, ∀ ω, physicalScreeningGapAt m hm (hr (time i)) (3*δ) ((U i).operator ω)) →
      (∀ i < n, 2*Real.pi*(lastStep i).radius ≤ 1 ∧ 4*(α*(lastStep i).radius^2) ≤ 1 ∧
        (lastStep i).width = B*(lastStep i).radius ∧ (lastStep i).width ≤ 8 ∧ 0 < (lastStep i).delta ∧
        screeningScheduleInputReach (Q (i+1))+ε*φ.radius ≤ G*(lastStep i).radius) →
      (∀ i < n, (μ i) {p | screeningEnergy m hm (lastStep i) (raw i) p 0 < 5*(lastStep i).delta} ≤
        ENNReal.ofReal (Real.exp (-(c*L)))) →
      (∀ i ≤ n, ∀ s ∈ Icc (time i) (next i), ‖b i s-(g^2/(1-rgCoefficient*g^2*s):ℝ)‖ ≤ D ∧ ‖b i s‖ ≤ B₀) →
      (∀ i ≤ n, ∀ s ∈ Ioo (time i) (next i), scaledCumulantNorm (-2) (r s) (E i s)+J₀*‖h i s‖ ≤
        F₀+F₁*Real.exp (-s)+F₂*Real.exp (-(T-s))) →
      ‖j n T-((1-rgCoefficient*g^2*T)^(-(1/4:ℝ)):ℝ)‖ ≤ κ^(-(1/4:ℝ))*
        (‖j 0 0-1‖+C*((F₀+R^2*B₀*J₀)*T+F₁+F₂)+(n:ℝ)*(Cj*L⁻¹^N)+2*heatContractionConstant*D*J₀*T) := by
  obtain ⟨C,hC,hRead⟩ := exists_physicalMarkedClockResidual_bound_of_ordinary_clock hm hα hα'
  obtain ⟨J₀,hJ₀,hMark⟩ := exists_physicalMarkedClock_zeroMode_and_mean_le hm hδ hα
  obtain ⟨Cj,L₀,hCj,hL₀,hJump⟩ := exists_physicalMarkedMixedDefectPrefixJump_le (P := P)
    hm hδ hα hG hB hc hM hJ₀ N
  refine ⟨C,Cj,J₀,L₀,hC,hCj,hJ₀,hL₀,?_,?_⟩
  · intro Ξ _ μ _ r₀ hr₀ U s r hr h₁ h₂ h₃ hGap
    exact (hMark μ hr₀ U s h₁ h₂ h₃ hGap).1
  intro φ W r₀ ε Bclamp L hr₀ hε hCl hL strength counterterm n Q time hTime T hZero hT
    g κ D F₀ F₁ F₂ B₀ hκ hMargin hD hF₀ hF₁ hF₂ hB₀ hBCap r R hr ht hθ init U raw μ Vraw h b j E next lastStep
    hHalf hπ hTime' hPrefix hRadius hRatio hPost hGeom hRare hCov hDefects
  have hrM : Monotone r := fun _ _ hab => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hab) hr₀.le
  have hNext (k : ℕ) (hk : k≤n) : next k ≤ T := by
    rcases hk.lt_or_eq with hk' | hk'
    · exact (if_neg hk'.ne).le.trans ((hTime (Nat.succ_le_of_lt hk')).trans hT)
    · subst k
      exact (if_pos rfl).le
  let d := δ/R^2
  have hd : 0 < d := div_pos hδ (sq_pos_of_pos (hr T))
  have hForm (i : ℕ) (hi : i≤n) (s : ℝ) (hs : s ∈ Icc (time i) (next i)) (ω) (f : UnitTorusDomain) :
      d*‖(f : UnitTorusL2)‖^2 ≤
        (⟪(f : UnitTorusL2),screenedOperator m (cutoffTime r₀ s) hm (cutoffTime_pos hr₀ s) ((U i).operator ω) f⟫_ℂ).re :=
    physicalScreeningGapAt_clockPrefix_form_lower hm hr₀ hδ (U i) (hNext i hi) (hRatio i hi) (hPost i hi) s hs ω f
  have hRad (s : ℝ) (hsT : s ≤ T) := (hrM hsT).trans hHalf
  have hSmall (s : ℝ) (hsT : s ≤ T) : r s ≤ 1 ∧ 2*Real.pi*r s ≤ 1 ∧ 4*(α*(r s)^2) ≤ 1 := by
    have h := hrM hsT
    exact ⟨(h.trans hHalf).trans (by norm_num),(mul_le_mul_of_nonneg_left h (by positivity)).trans hπ,
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hr s).le h 2) hα.le)
        (by norm_num)).trans hTime'⟩
  have hJ (i : ℕ) (hi : i≤n) (s : ℝ) (hs : s ∈ Icc (time i) (next i)) : ‖j i s‖ ≤ J₀ := by
    have hGap (ω) : physicalScreeningGapAt m hm (hr s) δ ((U i).operator ω) :=
      physicalScreeningGapAt_between hm (hr (time i)) (hr s) hδ (hrM hs.1)
        ((pow_le_pow_left₀ (hr s).le (hrM hs.2) 2).trans (hRatio i hi)) _ (hPost i hi ω)
    obtain ⟨h₁,h₂,h₃⟩ := hSmall s (hs.2.trans (hNext i hi))
    exact (hMark (μ i) hr₀ (U i) s h₁ h₂ h₃ (.of_forall hGap)).1
  have hJ' (i : ℕ) (hi : i<n) : ‖j (i+1) (time (i+1))-j i (time (i+1))‖ ≤ Cj*L⁻¹^N := by
    have hRs := hRatio i hi.le
    rw [show next i=time (i+1) from if_neg hi.ne] at hRs
    have hPostT : time (i+1) ≤ next (i+1) := by
      by_cases he : i+1=n
      · rw [show next (i+1)=T from if_pos he,he]
        exact hT
      · exact (if_neg he).ge.trans' (hTime (Nat.le_succ (i+1)))
    have hMarked := hJ (i+1) (Nat.succ_le_of_lt hi) _ ⟨le_rfl,hPostT⟩
    have hJV : ‖physicalMarkedClockMass (μ (i+1)) (r₀ := r₀) hm (raw (i+1)).operator (time (i+1))‖ ≤ J₀ := by
      rw [← physicalMarkedClockMass_valid_eq_raw hm L init (Q (i+1)) (time (i+1))]
      exact hMarked
    have hMass := (hCov i hi.le (time (i+1)) ⟨hTime (Nat.le_succ i),(if_neg hi.ne).ge⟩).2.trans hBCap
    have hh := (hJump φ W hr₀ hε hCl hL strength counterterm i Q time (hTime (Nat.le_succ i))
      ((hTime (Nat.succ_le_of_lt hi)).trans hT) hHalf (hPrefix i hi) (hRadius i hi) hRs
      (hPost i hi.le) (hPost (i+1) (Nat.succ_le_of_lt hi)) (hGeom i hi) (hRare i hi) hMass hJV).2
    change ‖physicalMarkedClockMass (μ (i+1)) (r₀ := r₀) hm
      (physicalScreeningValidOnProduct hm init (Q (i+1))).operator (time (i+1))-
      physicalMarkedClockMass (μ i) (r₀ := r₀) hm
        (physicalScreeningValidOnProduct hm init (Q i)).operator (time (i+1))‖ ≤ _
    rw [physicalMarkedClockMass_valid_eq_raw hm L init,physicalMarkedClockMass_valid_eq_raw hm L init]
    exact hh
  have hb (i : ℕ) (hi : i≤n) (s : ℝ) (hs : s ∈ Icc (time i) (next i)) :
      physicalArityFullMass (μ i) hθ (ordinaryEffectivePath hm r₀ (U i).operator s) 2 = b i s :=
    physicalArityFullMass_validEffectivePath (r₀ := r₀) P L (Q i) hm hθ init s 2
  have hResidual (i : ℕ) (hi : i≤n) (s : ℝ) (hs : s ∈ Ioo (time i) (next i)) :
      ‖physicalMarkedClockResidual (μ i) hm hr₀ hθ (U i).operator s‖ ≤
        C*(F₀+R^2*B₀*J₀)+(C*F₁)*Real.exp (-s)+(C*F₂)*Real.exp (-(T-s)) := by
    have hs' := Ioo_subset_Icc_self hs
    have hsT := hs'.2.trans (hNext i hi)
    have hR₂ : (r s)^2 ≤ R^2 := pow_le_pow_left₀ (hr s).le (hrM hsT) 2
    have hDom : (r s)^2 ≤ 1/2 := (pow_le_pow_left₀ (hr s).le (hRad s hsT) 2).trans (by norm_num)
    have hh := hRead φ W hr₀ hε hCl hδ strength counterterm L (Q i) hθ (norm_nonneg (h i s)) hB₀
      (hRatio i hi) (hPost i hi) hs' (hSmall s hsT).1 hDom le_rfl le_rfl (hCov i hi s hs').2 (hJ i hi s hs')
    have hSum := hDefects i hi s hs
    rw [mul_comm J₀] at hSum
    have hBnd := add_le_add hSum (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hR₂ hB₀) hJ₀)
    exact (hh.trans (mul_le_mul_of_nonneg_left hBnd hC)).trans_eq (by ring)
  have h := physicalMarkedClockPath_reference_from_transients_le hm hr₀ hθ init n Q time hTime hZero hT
    hκ hMargin hD hJ₀ hd (mul_nonneg hC hF₁) (mul_nonneg hC hF₂) hForm
    (fun i hi s hs => by
      change ‖physicalArityFullMass (μ i) hθ (ordinaryEffectivePath hm r₀ (U i).operator s) 2-
        (g^2/(1-rgCoefficient*g^2*s):ℝ)‖ ≤ D
      rw [hb i hi s hs]
      exact (hCov i hi s hs).1) hJ hResidual hJ'
  exact h.trans_eq (by ring)

end FixedMass
