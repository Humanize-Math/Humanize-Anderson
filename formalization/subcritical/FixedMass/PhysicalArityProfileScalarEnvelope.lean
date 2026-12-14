import FixedMass.PhysicalArityProfilePrefixCrude
import FixedMass.PhysicalArityMeanBand
import FixedMass.PhysicalCouplingLogRates

/-! The rough tails give a single scalar logarithmic envelope for the
ordinary arities. The mean restriction is the mean used by shooting. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass Classical ENNReal

noncomputable section
namespace FixedMass

local instance physicalArityProfileScalarEnvelopeUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem physicalArityProfile_enlarge_log_envelope
    {L g C A : ℝ} (hL : 1 ≤ L) (hg : 0 ≤ g) (hC : 1 ≤ C) (hA : C^5 ≤ A)
    {k₀ p k : ℕ} (hp : 5*(k₀+12) ≤ p) (hk : k ≤ 5) :
    ((C*(1+Real.log L)^(k₀+12))*g)^k ≤ (A*(1+Real.log L)^p)*g^k := by
  have hl : 1 ≤ 1+Real.log L := by linarith only [Real.log_nonneg hL]
  have hA₀ : 0 ≤ A := (pow_nonneg (zero_le_one.trans hC) 5).trans hA
  rw [mul_pow,mul_pow,← pow_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul ((pow_le_pow_right₀ hC hk).trans hA)
      (pow_le_pow_right₀ hl ((Nat.mul_comm _ _).le.trans ((Nat.mul_le_mul_right _ hk).trans hp)))
      (pow_nonneg (zero_le_one.trans hl) _) hA₀) (pow_nonneg hg _)

set_option maxHeartbeats 2300000 in
theorem exists_physicalArityProfile_prefix_scalar_envelope
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m δ α G rate strength : ℝ} {k₀ : ℕ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hG : 0 ≤ G) (hRate : 0 < rate)
    (hStrength : 0 < strength) (hk₀ : 1 ≤ k₀) :
    ∃ C L₀ : ℝ, 1 ≤ C ∧ 1 ≤ L₀ ∧
      ∀ (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
        {Bclamp ε r₀ : ℝ} (hBclamp : 0 ≤ Bclamp) (hε : 0 < ε) (hr₀ : 0 < r₀),
      L₀ ≤ logCutoff ε → ∀ (counterterm : ℝ) (n : ℕ) (Q : (j : ℕ) → Fin j → ScreeningRadius)
        (t : ℕ → ℝ) (ht : Monotone t) {S : ℝ}, t n ≤ S →
      let r (s : ℝ) := Real.exp s*r₀
      let hr (s : ℝ) := mul_pos (Real.exp_pos s) hr₀
      let L := logCutoff ε
      let U := clampedScreeningInitial hBclamp strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let Uv (j : ℕ) := physicalScreeningValidOnProduct hm U (Q j)
      let hT (s : ℝ) := mul_pos hα (cutoffTime_pos hr₀ s)
      let z := roughThreshold strength L k₀
      let β (j : ℕ) := if j=n then S else t (j+1)
      r S ≤ 1 → 2*Real.pi*r S ≤ 1 → 4*(α*(r S)^2) ≤ 1 →
      (∀ j ≤ n, screeningScheduleInputReach (Q j) + ε*φ.radius ≤ G*r (t j)) →
      (∀ j ≤ n, (r (β j))^2 ≤ (1+δ/2)*(r (t j))^2) →
      (∀ j ≤ n, ∀ p, physicalScreeningGapAt m hm (hr (t j)) (3*δ) ((Uv j).operator p)) →
      (∀ j ≤ n, ∀ s ∈ Icc (t j) (β j),
        physicalOrdinaryRoughTail P L m hm hr₀ hα U (Q j) s z ≤ Real.exp (-(rate*L*z^2))) →
      ∀ {A : ℝ}, C ≤ A → ∀ {p : ℕ}, 5*(k₀+12) ≤ p →
      ∀ j ≤ n, ∀ s ∈ Icc (t j) (β j), ∀ k, 1 ≤ k → k ≤ 5 →
        physicalArityProfile (physicalScreeningProductLaw P L (Q j)) (hT s)
          (ordinaryEffectivePath hm r₀ (Uv j).operator s) (r s) 8 k ≤
          ENNReal.ofReal ((A*(1+Real.log L)^p)*(coupling strength ε)^k) := by
  obtain ⟨C,L₀,hC,hL₀,hCrude⟩ := exists_physicalArityProfile_prefix_crude (P := P) (M := 5)
    hm hδ hα hG hRate hStrength hk₀
  refine ⟨C^5,L₀,one_le_pow₀ hC,hL₀,?_⟩
  intro φ W Bclamp ε r₀ hBclamp hε hr₀ hL counterterm n Q t ht S hS r hr L U Uv hT z β
    hR hπ hTime hReach hRatio hPost hTail A hA p hp j hj s hs k hk hk'
  have hh := hCrude φ W hBclamp hε hr₀ hL counterterm n Q t ht hS hR hπ hTime
    hReach hRatio hPost hTail j hj s hs k hk hk'
  have hL₁ := hL₀.trans hL
  rw [← coupling_eq_logCutoff_rpow (zero_le_one.trans hL₁)] at hh
  exact hh.trans (ENNReal.ofReal_le_ofReal (physicalArityProfile_enlarge_log_envelope hL₁
    (div_nonneg hStrength.le (Real.sqrt_nonneg _)) hC hA hp hk'))

theorem physicalArityFullMass_one_scaled_norm_eq_physicalNormalizedMean_of_entry
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {m r₀ α δ ε B : ℝ} (hm : 0 < m) (hr₀ : 0 < r₀) (hα : 0 < α) (hδ : 0 < δ) (hB : 0 ≤ B)
    (strength C L : ℝ) {n : ℕ} (Q : Fin n → ScreeningRadius) {u v s : ℝ} :
    let μ := physicalScreeningProductLaw P L Q
    let init := clampedScreeningInitial hB strength ε C (φ.sample W ε) (φ.measurable_sample W ε)
    let U := physicalScreeningValidOnProduct hm init Q
    let r (s : ℝ) := Real.exp s*r₀
    let hr (s : ℝ) := mul_pos (Real.exp_pos s) hr₀
    let hT := mul_pos hα (cutoffTime_pos hr₀ s)
    let V := ordinaryEffectivePath hm r₀ U.operator s
    (r v)^2 ≤ (1+δ/2)*(r u)^2 →
    (∀ p, physicalScreeningGapAt m hm (hr u) (3*δ) (U.operator p)) →
    s ∈ Icc u v →
    (r s)^2*‖physicalArityFullMass μ hT V 1‖ =
      |physicalNormalizedMean P L m hm r₀ hB strength ε (φ.sample W ε)
        (φ.measurable_sample W ε) Q (unitTorusConstantDomain : UnitTorusL2) (C,s)| := by
  intro μ init U r hr hT V hRatio hPost hs
  have hrM : Monotone r := fun _ _ hab ↦ mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hab) hr₀.le
  have hRatio' := (pow_le_pow_left₀ (hr s).le (hrM hs.2) 2).trans hRatio
  rw [unitTorusConstantDomain_coe_eq_fourierBasis]
  exact physicalArityFullMass_one_scaled_norm_eq_physicalNormalizedMean φ W hm hr₀ hT hδ hB strength C L s Q
    (fun p ↦ physicalScreeningGapAt_between hm (hr u) (hr s) hδ (hrM hs.1) hRatio' _ (hPost p))

end FixedMass
