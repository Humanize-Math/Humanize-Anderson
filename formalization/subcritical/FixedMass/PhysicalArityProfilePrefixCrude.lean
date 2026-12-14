import FixedMass.PhysicalArityProfileOriginTail

/-! The origin tails on a finite reached prefix give the common
crude ordinary hierarchy over all its intervals. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass Classical ENNReal

noncomputable section
namespace FixedMass

local instance physicalArityProfilePrefixCrudeUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2300000 in
theorem exists_physicalArityProfile_prefix_crude
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m δ α A c strength : ℝ} {M k₀ : ℕ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hA : 0 ≤ A) (hc : 0 < c)
    (hstrength : 0 < strength) (hk₀ : 1 ≤ k₀) :
    ∃ C L₀ : ℝ, 1 ≤ C ∧ 1 ≤ L₀ ∧
      ∀ (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
        {Bclamp ε r₀ L : ℝ} (hBclamp : 0 ≤ Bclamp) (hε : 0 < ε) (hr₀ : 0 < r₀),
      L₀ ≤ L → ∀ (counterterm : ℝ) (n : ℕ) (Q : (j : ℕ) → Fin j → ScreeningRadius)
        (t : ℕ → ℝ) (ht : Monotone t) {S : ℝ}, t n ≤ S →
      let r (s : ℝ) := Real.exp s*r₀
      let hr (s : ℝ) := mul_pos (Real.exp_pos s) hr₀
      let μ (j : ℕ) := physicalScreeningProductLaw P L (Q j)
      let U := clampedScreeningInitial hBclamp strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let Uv (j : ℕ) := physicalScreeningValidOnProduct hm U (Q j)
      let V (j : ℕ) := ordinaryEffectivePath hm r₀ (Uv j).operator
      let hT (s : ℝ) := mul_pos hα (cutoffTime_pos hr₀ s)
      let z := roughThreshold strength L k₀
      let β (j : ℕ) := if j=n then S else t (j+1)
      r S ≤ 1 → 2*Real.pi*r S ≤ 1 → 4*(α*(r S)^2) ≤ 1 →
      (∀ j ≤ n, screeningScheduleInputReach (Q j) + ε*φ.radius ≤ A*r (t j)) →
      (∀ j ≤ n, (r (β j))^2 ≤ (1+δ/2)*(r (t j))^2) →
      (∀ j ≤ n, ∀ p, physicalScreeningGapAt m hm (hr (t j)) (3*δ) ((Uv j).operator p)) →
      (∀ j ≤ n, ∀ s ∈ Icc (t j) (β j),
        physicalOrdinaryRoughTail P L m hm hr₀ hα U (Q j) s z ≤ Real.exp (-(c*L*z^2))) →
      ∀ j ≤ n, ∀ s ∈ Icc (t j) (β j), ∀ k, 1 ≤ k → k ≤ M →
        physicalArityProfile (μ j) (hT s) (V j s) (r s) 8 k ≤
          ENNReal.ofReal (((C*(1+Real.log L)^(k₀+12))*(strength*L^(-1/2 : ℝ)))^k) := by
  obtain ⟨C,L₀,hC,hL₀,h⟩ := exists_physicalArityProfile_valid_clock_envelope_of_origin_tail
    (P := P) (M := M) hm hδ hα hA hc hstrength hk₀
  refine ⟨C,L₀,hC,hL₀,?_⟩
  intro φ W Bclamp ε r₀ L hBclamp hε hr₀ hL C' n Q t ht S hn r hr μ U Uv V hT z β
    hR hπ hTime hReach hRatio hEntry hTail j hj s hs
  have hrM : Monotone r := fun _ _ hab ↦ mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hab) hr₀.le
  have hβ : β j ≤ S := by
    by_cases h : j=n
    · simp only [β,if_pos h,le_refl]
    · exact (if_neg h).le.trans ((ht (lt_of_le_of_ne hj h)).trans hn)
  have hSmall := hrM (hs.2.trans hβ)
  have hGap (p : Ω × (Fin j → UnitTorusCandidate)) :
      physicalScreeningGapAt m hm (hr s) δ ((Uv j).operator p) :=
    physicalScreeningGapAt_between hm (hr (t j)) (hr s) hδ (hrM hs.1)
      ((pow_le_pow_left₀ (hr s).le (hrM hs.2) 2).trans (hRatio j hj)) _ (hEntry j hj p)
  exact h φ W hBclamp hε hr₀ s hL C' (Q j) (hSmall.trans hR)
    ((mul_le_mul_of_nonneg_left hSmall (by positivity)).trans hπ)
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hr s).le hSmall 2) hα.le) (by norm_num)).trans hTime)
    ((hReach j hj).trans (mul_le_mul_of_nonneg_left (hrM hs.1) hA)) hGap (hTail j hj s hs)

end FixedMass
