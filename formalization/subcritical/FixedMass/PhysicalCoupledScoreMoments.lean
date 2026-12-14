import FixedMass.PhysicalLocalScoreCounts
import FixedMass.PhysicalContourGaussianTail
import FixedMass.PhysicalCoupledGaussianMarksLaw

/-! Conditional integrability of the relative physical score against
every bounded measurable observable of the real inputs. -/

open Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal FixedMass InnerProductSpace NNReal

noncomputable section
namespace FixedMass

local instance physicalCoupledScoreMoments_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

namespace PhysicalCoupledLocationStage

set_option maxHeartbeats 850000 in
theorem integrable_relative_insert_score_observable
    (A L m : ℝ) (hm : 0 < m) (K : ℝ≥0) (z : UnitTorus) (M B : ℝ)
    (ss : List PhysicalCoupledLocationStage) (U V : ScreeningPotentialSection ℝ)
    (q : ScreeningRadius) (v : ℝ≥0) (x : UnitTorus) (P : History ss → ScreeningPotentialSection ℝ)
    (F : ℝ → History ss → ℝ) (hFM : ∀ b, Measurable (fun t ↦ F t b))
    (hF₀ : ∀ t b, 0 ≤ F t b) (hF : ∀ t b, F t b ≤ B) :
    let I (b : History ss) (t : ℝ) :=
      (physicalActivationScoreEvent m hm q (P b) x).indicator (fun _ ↦ (1 : ℝ)) t
    let C (b : History ss) (t : ℝ) := |t| / (v : ℝ) +
      (physicalActivationScoreConstant q K : ℝ)*(8+32*Real.exp 2) +
      historyRelativeRareCount A L m hm K z M t (ss.map left) U (leftHistory ss b) +
      historyRelativeRareCount A L m hm K z M t (ss.map right) V (rightHistory ss b)
    let G (t : ℝ) (b : History ss) := I b t*C b t*F t b
    let Z (p : ℝ × HistoryMarks ss) := G p.1 (realizedHistory m hm p.1 p.1 ss U V p.2)
    let μ := (gaussianReal 0 v).prod (historyMarkLaw ss)
    Integrable Z μ := by
  intro I C G Z μ
  let D (rs : List ScreeningLocationStage) :=
    (rs.map fun s ↦ localStageScoreFactor s.radius K A L*(s.count : ℝ)).sum
  let Q := (physicalActivationScoreConstant q K : ℝ)*(8+32*Real.exp 2)
  let C₀ := Q + D (ss.map left) + D (ss.map right)
  have hI₀ (b : History ss) (t : ℝ) : 0 ≤ I b t := indicator_nonneg (fun _ _ ↦ zero_le_one) t
  have hI₁ (b : History ss) (t : ℝ) : I b t ≤ 1 := by
    dsimp only [I]
    by_cases h : t ∈ physicalActivationScoreEvent m hm q (P b) x
    · rw [indicator_of_mem h]
    · rw [indicator_of_not_mem h]
      exact zero_le_one
  have hIM (b : History ss) : Measurable (I b) := by
    exact (show Measurable (fun _ : ℝ ↦ (1 : ℝ)) from measurable_const).indicator
      (measurableSet_physicalActivationScoreEvent m hm q (P b) x)
  have hC₀ (b : History ss) (t : ℝ) : 0 ≤ C b t := by
    have hL := (historyRelativeRareCount_bounds A L m hm K z M t (ss.map left) U (leftHistory ss b)).1
    have hR := (historyRelativeRareCount_bounds A L m hm K z M t (ss.map right) V (rightHistory ss b)).1
    dsimp only [C]
    exact add_nonneg (add_nonneg (add_nonneg (div_nonneg (abs_nonneg _) v.coe_nonneg)
      (by positivity)) hL) hR
  have hC₁ (b : History ss) (t : ℝ) : C b t ≤ |t| / (v : ℝ)+C₀ := by
    have hL := (historyRelativeRareCount_bounds A L m hm K z M t (ss.map left) U (leftHistory ss b)).2
    have hR := (historyRelativeRareCount_bounds A L m hm K z M t (ss.map right) V (rightHistory ss b)).2
    dsimp only [C,C₀,Q,D]
    linarith only [hL,hR]
  have hCM (b : History ss) : Measurable (C b) :=
    (((measurable_id.abs.div_const _).add measurable_const).add
      (measurable_historyRelativeRareCount A L m hm K z M (ss.map left) U (leftHistory ss b))).add
      (measurable_historyRelativeRareCount A L m hm K z M (ss.map right) V (rightHistory ss b))
  have hGM (b : History ss) : Measurable (fun t ↦ G t b) :=
    ((hIM b).mul (hCM b)).mul (hFM b)
  have hZM : Measurable Z := Complex.continuous_re.measurable.comp
    (measurable_realizedHistory_phase m hm ss U V (fun t b ↦ (G t b : ℂ))
      (fun b ↦ Complex.continuous_ofReal.measurable.comp (hGM b)))
  have hMom : Integrable (fun p : ℝ × HistoryMarks ss ↦ |p.1|) μ := by
    have h := integrable_abs_centeredGaussian v
    have hFst : μ.map Prod.fst = gaussianReal 0 v := by
      simp [μ,Measure.map_fst_prod]
    rw [← hFst] at h
    exact h.comp_measurable measurable_fst
  have hDom := ((hMom.div_const (v : ℝ)).add (integrable_const C₀)).mul_const B
  apply hDom.mono' hZM.aestronglyMeasurable
  exact ae_of_all _ fun p ↦ by
    let b := realizedHistory m hm p.1 p.1 ss U V p.2
    let t := p.1
    change ‖I b t*C b t*F t b‖ ≤ (|t| / (v : ℝ)+C₀)*B
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hI₀ b t) (hC₀ b t)) (hF₀ t b))]
    exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (hC₀ b t) (hI₁ b t)) (hF₀ t b)).trans
      (mul_le_mul (hC₁ b t) (hF t b) (hF₀ t b) ((hC₀ b t).trans (hC₁ b t)))

end PhysicalCoupledLocationStage
end FixedMass
