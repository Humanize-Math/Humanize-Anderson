import FixedMass.PhysicalCandidateCountTail
import FixedMass.PhysicalCandidateGrid

/-! The quantitative weighted count at one radius of the actual screening
schedule, in a ball of a fixed multiple of the translation radius. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal FixedMass Topology
noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1600000 in
theorem eventually_physicalLastRareCandidateCount_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (m : ℝ) (hm : 0 < m) {D B c γ A : ℝ} (hD : 0 ≤ D) (hB : 0 < B) (hc : 0 < c) (hγ : 0 < γ)
    (hA : 1 ≤ A) (k : ℕ) (strength : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ ε in cutoffFilter, 0 < ε → ∀ (counterterm r I : ℝ) (n : ℕ)
      (q : Fin (n+1) → ScreeningRadius),
      let Q := q (Fin.last n)
      let b := Q.radius
      let L := logCutoff ε
      let U := clampedScreeningInitial hD strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      c * ε ≤ b → b ≤ r → r ≤ 1 → Q.width = B * b → Q.width ≤ 8 →
      2 * (b + Q.inputReach + screeningScheduleInputReach (q ∘ Fin.castSucc) + ε * φ.radius) ≤ (k : ℝ) * (b / 2) →
      2 * (1 - scaleFraction ε c b) + γ ≤ I →
      physicalScreeningProductLaw P L (q ∘ Fin.castSucc)
        {p | screeningEnergy m hm Q (physicalScreeningOnProduct m hm U (q ∘ Fin.castSucc)) p 0 < 5 * Q.delta} ≤
          ENNReal.ofReal (Real.exp (-I * L)) →
      ∀ x : UnitTorus, (physicalScreeningProductLaw P L q).real {p |
        (((2*k+1)^4 : ℕ) : ℝ) * L ^ 6 < (b/r)^2 *
          physicalLastRareCandidateCount m hm U q (Metric.closedBall x (A*r)) p} ≤ C * Real.exp (-(L ^ 2)) := by
  let F := (11 * A) ^ (4 : ℕ)
  let C₀ := F * c⁻¹ ^ 2 * ((2 * (1 + 2 * B)) ^ 4 + 1)
  let C := (F * c⁻¹ ^ 4) + (((2*k+1)^4 : ℕ) : ℝ) * Real.exp ((Real.exp 1 - 1) * C₀)
  have hF : 0 ≤ F := by dsimp only [F]; positivity
  have hC : 0 ≤ C := by dsimp only [C,F]; positivity
  refine ⟨C,hC,?_⟩
  have hLog := tendsto_logCutoff_atTop
  have hLarge : ∀ᶠ L : ℝ in atTop, 32 ≤ L * Real.log L := by
    filter_upwards [eventually_ge_atTop (32 : ℝ),Real.tendsto_log_atTop.eventually_ge_atTop 1] with L hL hLogL
    exact hL.trans (le_mul_of_one_le_right (by linarith only [hL]) hLogL)
  filter_upwards [eventually_physicalRareCandidateWeight_budget hB hc hγ,
    eventually_inverseRadius_four_mul_occupancyTail_le hc,hLog.eventually_ge_atTop 1,hLog.eventually hLarge]
    with ε hBudget hOccupancy hL hOccLarge
  intro hε counterterm r I n q Q b L U hb hbr hr hWidth hSmall hReach hI hRare x
  have hb₀ : 0 < b := Q.radius_pos
  have hr₀ := hb₀.trans_le hbr
  have hAr : b ≤ A*r := hbr.trans (le_mul_of_one_le_left hr₀.le hA)
  obtain ⟨N,J,hN,_hCover,hNmax,hJ,hCard⟩ := exists_unitScreeningGrid_local_cover hb₀ (hbr.trans hr) hAr x
  have hN₀ : 0 < (N : ℝ) := by exact_mod_cast hN
  have hGridScale : (k : ℝ) * (b/2) ≤ (k : ℝ) / (N : ℝ) := by
    have hInv := inv_anti₀ hN₀ hNmax
    have h := mul_le_mul_of_nonneg_left hInv (Nat.cast_nonneg k)
    simpa only [div_eq_mul_inv,mul_inv_rev,inv_inv,mul_comm (b : ℝ) (2 : ℝ)⁻¹,← mul_assoc] using h
  let w := (b/r)^2
  have hw : w ∈ Icc 0 1 := ⟨sq_nonneg _,pow_le_one₀ (div_nonneg hb₀.le hr₀.le) ((div_le_one hr₀).2 hbr)⟩
  let M := (2 * (1 + 2*B))^4 * L^2 * Real.exp (-I*L) + Real.exp (-((B/8)^4 * L^2))
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hWeight : (J.card : ℝ) * w ≤ F * b⁻¹ ^ 2 := by
    refine (mul_le_mul_of_nonneg_right hCard hw.1).trans ?_
    have hEq : (11 * (A * r / b)) ^ 4 * w = F * b⁻¹ ^ 2 * r ^ 2 := by
      dsimp only [F,w]
      field_simp [hr₀.ne',hb₀.ne']
      ring
    rw [hEq]
    exact mul_le_of_le_one_right (mul_nonneg hF (sq_nonneg _)) (pow_le_one₀ hr₀.le hr)
  have hLocal : (J.card : ℝ) * w * M ≤ C₀ := by
    refine (mul_le_mul_of_nonneg_right hWeight hM).trans ?_
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hBudget b I hb hI) hF).trans_eq (by dsimp only [C₀]; ring)
  have hOcc := measureReal_physicalLastCandidateOccupancy_union_ge P q hL hOccLarge J (unitScreeningGridCentre N)
  have hOcc' : (J.card : ℝ) * Real.exp (-(L ^ 4 * Real.log L) / 2) ≤
      (F * c⁻¹ ^ 4) * Real.exp (-(L ^ 2)) := by
    have hJ' : (J.card : ℝ) ≤ F * b⁻¹ ^ 4 := by
      refine hCard.trans ?_
      rw [show (11 * (A * r / b)) ^ 4 = F * b⁻¹ ^ 4 * r ^ 4 by dsimp only [F]; rw [div_eq_mul_inv]; ring]
      exact mul_le_of_le_one_right (mul_nonneg hF (pow_nonneg (inv_nonneg.mpr hb₀.le) _)) (pow_le_one₀ hr₀.le hr)
    refine (mul_le_mul_of_nonneg_right hJ' (Real.exp_nonneg _)).trans ?_
    simp only [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hOccupancy b hb) hF
  have hCount := measure_weighted_physicalLastRareCandidateCount_le φ W m hm hD hB.le hε strength counterterm
    L q hN k (hReach.trans hGridScale) hWidth hSmall (Real.exp_nonneg (-I*L)) hRare
      (Metric.closedBall x (A*r)) J hJ hw (pow_nonneg (zero_le_one.trans hL) 4) (L^2)
  dsimp only at hCount
  rw [show L ^ 4 * (((2*k+1)^4 : ℕ) : ℝ) * L^2 = (((2*k+1)^4 : ℕ) : ℝ) * L^6 by ring] at hCount
  let d : ℝ := ((2*k+1)^4 : ℕ)
  have hChernoff : d * Real.exp ((Real.exp 1-1) * ((J.card : ℝ) * w * M) - L^2) ≤
      (d * Real.exp ((Real.exp 1-1) * C₀)) * Real.exp (-(L^2)) := by
    calc
      _ ≤ d * Real.exp ((Real.exp 1-1) * C₀ - L^2) := mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (sub_le_sub_right
          (mul_le_mul_of_nonneg_left hLocal (sub_nonneg.mpr (Real.one_le_exp zero_le_one))) _)) (Nat.cast_nonneg _)
      _ = _ := by rw [sub_eq_add_neg,Real.exp_add,mul_assoc]
  exact (hCount.trans (add_le_add (hOcc.trans hOcc') hChernoff)).trans_eq (by dsimp only [C,d]; ring)

end FixedMass
