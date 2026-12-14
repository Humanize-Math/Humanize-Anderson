import FixedMass.PhysicalCovarianceFirstExit
import FixedMass.PhysicalOrdinaryMassPrefixJump
import FixedMass.PhysicalOrdinaryMassValidDrifts
import FixedMass.PhysicalOrdinaryJumpBudget

/-! Closing the covariance band on an actual screened clock uses
the true zero-mode jumps and continuous ordinary intervals. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass Classical ENNReal Topology

noncomputable section
namespace FixedMass

local instance physicalOrdinaryCovarianceBandWithJumpsUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2600000 in
theorem eventually_physicalOrdinaryCovariance_band_with_jumps
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m δ α G B c rate strength Bmass C : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hα' : α ≤ 1/4) (hG : 0 ≤ G)
    (hB : 16 ≤ B) (hc : 0 < c) (hRate : 0 < rate) (hStrength : 0 < strength)
    (hCrit : strength < lambdaCritical) (hBmass : (discriminant strength)⁻¹ < Bmass) (hC : 0 ≤ C) (k : ℕ) :
    ∀ᶠ ε in cutoffFilter,
      let r₀ := c*ε
      let L := logCutoff ε
      let g := coupling strength ε
      let Smax := terminalPhysicalClock c ε
      let E := C*covarianceClockErrorRate strength k L (terminalPhysicalRadius ε)
      let M := Bmass*g^2
      let d := ((Bmass-(discriminant strength)⁻¹)/3)*g^2
      ∀ (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
        {Bclamp : ℝ} (hε : 0 < ε) (hBclamp : 0 ≤ Bclamp) (counterterm : ℝ) (n : ℕ)
        (Q : (j : ℕ) → Fin j → ScreeningRadius) (t : ℕ → ℝ) (ht : Monotone t) (h₀ : t 0 = 0)
        {S : ℝ}, t n ≤ S → S ≤ Smax →
      let r (s : ℝ) := Real.exp s*r₀
      let hr₀ := mul_pos hc hε
      let hr (s : ℝ) := mul_pos (Real.exp_pos s) hr₀
      let hθ := mul_pos hα (sq_pos_of_pos (hr S))
      let μ (j : ℕ) := physicalScreeningProductLaw P L (Q j)
      let init := clampedScreeningInitial hBclamp strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let U (j : ℕ) := physicalScreeningValidOnProduct hm init (Q j)
      let raw (j : ℕ) := physicalScreeningOnProduct m hm init (Q j)
      let Vraw (j : ℕ) := ordinaryEffectivePath hm r₀ (raw j).operator
      let b (j : ℕ) (s : ℝ) := physicalArityFullMass (μ j) hθ (Vraw j s) 2
      let last (j : ℕ) := Q (j+1) (Fin.last j)
      let β (j : ℕ) := if j=n then S else t (j+1)
      (r S)^2 ≤ 1/2 →
      (∀ j < n, Q (j+1) ∘ Fin.castSucc = Q j) →
      (∀ j < n, (last j).radius = r (t (j+1))) →
      (∀ j ≤ n, (r (β j))^2 ≤ (1+δ/2)*(r (t j))^2) →
      (∀ j ≤ n, ∀ p, physicalScreeningGapAt m hm (hr (t j)) (3*δ) ((U j).operator p)) →
      (∀ j < n, 2*Real.pi*(last j).radius ≤ 1 ∧ 4*(α*(last j).radius^2) ≤ 1 ∧
        (last j).width = B*(last j).radius ∧ (last j).width ≤ 8 ∧ 0 < (last j).delta ∧
        screeningScheduleInputReach (Q (j+1))+ε*φ.radius ≤ G*(last j).radius) →
      (∀ j < n, (μ j) {p | screeningEnergy m hm (last j) (raw j) p 0 < 5*(last j).delta} ≤
        ENNReal.ofReal (Real.exp (-(rate*L)))) →
      ‖b 0 0-(covarianceClockReference strength L 0 : ℂ)‖ ≤ E →
      (∀ j ≤ n, (∀ i < j, ∀ s ∈ Icc (t i) (β i), ‖b i s‖ ≤ M) →
        ∀ T ∈ Icc (t j) (β j), (∀ s ∈ Icc (t j) T, ‖b j s‖ ≤ M) →
        ‖b j T-(covarianceClockReference strength L T : ℂ)‖ ≤ E*Real.exp ((2*rgCoefficient*M)*T)) →
      ∀ j ≤ n, ∀ T ∈ Icc (t j) (β j), ‖b j T‖ < M-d := by
  obtain ⟨J,L₀,hJ,hL₀,hJump⟩ := exists_physicalOrdinaryMassPrefixJump_le (P := P)
    hm hδ hα hG hB hRate 6
  obtain ⟨D,K,H,hD,hK,hH,hDrift⟩ := exists_physicalOrdinaryMassValidDrifts_le hα hα'
  let d₀ := (Bmass-(discriminant strength)⁻¹)/3
  have hd₀ : 0 < d₀ := div_pos (sub_pos.mpr hBmass) (by norm_num)
  have hd := ((coupling_tendsto_real_cutoff_zero strength).pow 3).eventually_le_const
    (show (0:ℝ)^3 < d₀ by simpa only [zero_pow (by decide : (3:ℕ) ≠ 0)] using hd₀)
  filter_upwards [eventually_physicalCovariance_no_first_exit hStrength hCrit hc hBmass hC k,
    eventually_physicalOrdinary_jump_budget hStrength (show (0:ℝ) ≤ 1 by norm_num) hJ,
    tendsto_logCutoff_atTop.eventually_ge_atTop L₀,hd] with ε hExit hJumpRate hL hdε
  intro r₀ L g Smax E M d φ W Bclamp hε hBclamp counterterm n Q t ht h₀ S hS hSmax
    r hr₀ hr hθ μ init U raw Vraw b last β hHalf hPrefix hRadius hRatio hPost hGeom hRare hInit hApprox
  have hL₁ := hL₀.trans hL
  have hβ (j : ℕ) (hj : j ≤ n) : β j ≤ S := by
    by_cases h : j=n
    · simp only [β,if_pos h,le_refl]
    · exact (if_neg h).le.trans ((ht (lt_of_le_of_ne hj h)).trans hS)
  have hClock (j : ℕ) (hj : j ≤ n) : 0 ≤ t j ∧ t j ≤ β j ∧ β j ≤ Smax := by
    refine ⟨h₀ ▸ ht (Nat.zero_le j),?_,(hβ j hj).trans hSmax⟩
    by_cases h : j=n
    · subst j
      exact hS.trans (if_pos rfl).ge
    · exact (ht (Nat.le_succ j)).trans (if_neg h).ge
  have hrM : Monotone r := fun _ _ hab ↦ mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hab) hr₀.le
  have hCont (j : ℕ) (hj : j ≤ n) : ContinuousOn (b j) (Icc (t j) (β j)) := by
    intro s hs
    have hSmall := (pow_le_pow_left₀ (hr _).le (hrM (hβ j hj)) _).trans hHalf
    obtain ⟨_,_,_,hDb,_⟩ := hDrift φ W hm hr₀ hε hBclamp hδ hθ strength counterterm L (Q j)
      hSmall (hRatio j hj) (hPost j hj) s hs
    exact hDb.continuousAt.continuousWithinAt
  have hR : r S ≤ 1 := by nlinarith only [hHalf,sq_nonneg (r S-1)]
  have hEJ : J*L⁻¹^6 ≤ d := by
    have hh := (hJumpRate 1 (by simpa only [Nat.cast_one,one_mul] using hL₁)).1
    rw [Nat.cast_one,one_mul] at hh
    exact hh.trans ((by ring : g^5 = g^3*g^2).le.trans (mul_le_mul_of_nonneg_right hdε (sq_nonneg _)))
  have hJ' (j : ℕ) (hj : j < n) : ‖b (j+1) (t (j+1))-b j (β j)‖ ≤ d := by
    have hβj : β j = t (j+1) := if_neg hj.ne
    have hRatio' : (r (t (j+1)))^2 ≤ (1+δ/2)*(r (t j))^2 := by rw [← hβj]; exact hRatio j hj.le
    have hh := hJump φ W hr₀ hε hBclamp hL strength counterterm j Q t (ht (Nat.le_succ j))
      ((ht hj).trans hS) hR (hPrefix j hj) (hRadius j hj) hRatio' (hPost j hj.le)
      (hPost (j+1) hj) (hGeom j hj) (hRare j hj)
    rw [hβj]
    exact hh.1.trans hEJ
  exact hExit t β b hCont hClock h₀ (by rwa [h₀]) hJ' hApprox

end FixedMass
