import FixedMass.PhysicalCumulantWeightedCrude
import FixedMass.PhysicalUniformRoughMoments
import FixedMass.CumulantLogCutoff

/-! The weighted (O_*(g^k)) bound in v9, §4.1, with explicit logarithmic
power and the ordinary/marked homogeneity. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {P : Measure Ω}
  [IsProbabilityMeasure P]

def cumulantSlotCount (marked : I → Bool) (slot : Bool) : ℕ :=
  (Finset.univ.filter fun i ↦ marked i = slot).card

theorem cumulantSlotCount_add (marked : I → Bool) :
    cumulantSlotCount marked true + cumulantSlotCount marked false = Fintype.card I := by
  classical
  have h := Finset.filter_card_add_filter_neg_card_eq_card (s := (Finset.univ : Finset I)) (fun i ↦ marked i = true)
  simpa only [cumulantSlotCount,Bool.not_eq_true,Finset.card_univ] using h

private theorem prod_cumulantSlot_constants (marked : I → Bool) (trueValue falseValue : ℝ) :
    (∏ i, if marked i then trueValue else falseValue) =
      trueValue ^ cumulantSlotCount marked true * falseValue ^ cumulantSlotCount marked false := by
  rw [Finset.prod_ite]
  simp only [cumulantSlotCount,Finset.prod_const,Bool.not_eq_true]

def cumulantScalePower (ell : ℕ) (marked : I → Bool) : ℤ :=
  4 * (cumulantSlotCount marked true : ℤ) + 6 * (cumulantSlotCount marked false : ℤ) - 4 * (ell : ℤ)

theorem cumulantScalePower_eq_ratio {r : ℝ} (hr : 0 < r) (ell : ℕ) (marked : I → Bool) :
    r ^ cumulantScalePower ell marked = (∏ i, if marked i then r^4 else r^6) / r^(4*ell) := by
  rw [prod_cumulantSlot_constants,← pow_mul,← pow_mul,← pow_add]
  rw [← zpow_natCast r (4*ell),← zpow_natCast r (4*cumulantSlotCount marked true + 6*cumulantSlotCount marked false),
    ← zpow_sub₀ hr.ne']
  congr 1

set_option maxHeartbeats 1500000 in
theorem exists_physicalRelativeScreenedCumulant_weighted_polylog_of_rough
    {m δ α A c strength : ℝ} {ell k₀ : ℕ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hA : 0 ≤ A)
    (hc : 0 < c) (hstrength : 0 < strength) (hk₀ : 1 ≤ k₀) (hCard : 0 < Fintype.card I)
    (e : I × Bool ≃ Fin (ell + 1)) (marked : I → Bool) :
    let k := cumulantSlotCount marked false
    ∃ C L₀ : ℝ, 0 ≤ C ∧ 1 ≤ L₀ ∧
      ∀ {n : ℕ} (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
        {Bclamp ε r L : ℝ} (hBclamp : 0 ≤ Bclamp) (hε : 0 < ε) (hr : 0 < r),
      L₀ ≤ L → r ≤ 1 → 2 * Real.pi * r ≤ 1 → 4 * (α * r ^ 2) ≤ 1 →
      ∀ (counterterm : ℝ) (q : Fin n → ScreeningRadius),
      screeningScheduleInputReach q + ε * φ.radius ≤ A * r →
      let μ := physicalScreeningProductLaw P L q
      let U := physicalScreeningOnProduct m hm
        (clampedScreeningInitial hBclamp strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)) q
      let K := cutoffGreen m (r ^ 2) hm (pow_pos hr 2)
      let ht := mul_pos hα (sq_pos_of_pos hr)
      let F := fun j p ↦ if marked j then effectiveMarked K (U.operator p) else effectivePotential K (U.operator p)
      let V := fun p ↦ effectivePotential K (U.operator p)
      let z := roughThreshold strength L k₀
      (∀ᵐ p ∂μ, physicalScreeningGapAt m hm hr δ (U.operator p)) →
      (∀ x : UnitTorus, μ (physicalRoughKernelGood ht r z V x)ᶜ ≤
        ENNReal.ofReal (Real.exp (-(c * L * z ^ 2)))) →
      scaledCumulantNorm (cumulantScalePower ell marked) r (physicalRelativeCumulant μ ht F e) ≤
        C * (1 + Real.log L) ^ (k * k₀ + 4 * ell + 8) * (strength * L ^ (-1 / 2 : ℝ)) ^ k := by
  intro k
  obtain ⟨D,C,γ,hD,hC,hγ,hCrude⟩ := exists_physicalRelativeScreenedCumulant_weighted_crude
    (P := P) hm hδ hα hA hCard e
  obtain ⟨L₀,hL₀,hMom⟩ := exists_screenedRoughKernelSupremum_moment_uniform hm hδ hα hc hstrength hk₀ hCard
  let M := cumulantWeightSum I * D ^ cumulantSlotCount marked true
  have hM : 0 ≤ M := mul_nonneg (cumulantWeightSum_nonneg I) (pow_nonneg hD _)
  obtain ⟨C',hC',hCut⟩ := exists_cumulant_log_split_bound hγ hstrength hM hC ell k k₀
  refine ⟨C',L₀,hC',hL₀,?_⟩
  intro n φ W Bclamp ε r L hBclamp hε hr hL hr₁ hπr hTime counterterm q hReach
    μ U K ht F V z hGap hTail
  have hL₁ := hL₀.trans hL
  obtain ⟨T,hT,hCutT⟩ := hCut hL₁
  have hZ : 0 ≤ 2 * z := by
    dsimp only [z,roughThreshold]
    have hBase := le_add_of_nonneg_right (a := (1 : ℝ)) (Real.log_nonneg hL₁)
    have hL := zero_le_one.trans hL₁
    positivity
  have hM' := hMom μ hL hr hr₁ hπr hTime U hGap hTail
  have h := hCrude φ W hBclamp hε hr hr₁ hπr hTime hZ hT strength counterterm L q hReach marked hGap
    (fun x ↦ (hM' x).1) (fun x ↦ (hM' x).2)
  rw [prod_cumulantSlot_constants marked D (2*z),← mul_assoc (cumulantWeightSum I)] at h
  rw [scaledCumulantNorm,cumulantScalePower_eq_ratio hr]
  exact h.trans hCutT

end FixedMass
