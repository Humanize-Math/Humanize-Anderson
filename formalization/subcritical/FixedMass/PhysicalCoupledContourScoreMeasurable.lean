import FixedMass.PhysicalConditionalLocalComparison
import FixedMass.PhysicalCoupledFrozenReadouts

/-! Measurability and integrability of the actual relative score and
inserted rarity in a fixed count and centre fibre. -/

open Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators FixedMass NNReal

namespace FixedMass
noncomputable section

local instance physicalCoupledContourScoreMeasurable_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

namespace PhysicalCoupledLocationStage

def frozenContourScore (A L m : ℝ) (hm : 0 < m) (K : ℝ≥0) (z : UnitTorus) (M : ℝ)
    (ss : List PhysicalCoupledLocationStage) (U V : ScreeningPotentialSection ℝ)
    (q : ScreeningRadius) (v : ℝ≥0) (u : ℝ × HistoryMarks ss) : ℝ :=
  let b := realizedHistory m hm u.1 u.1 ss U V u.2
  |u.1| / (v : ℝ) + (physicalActivationScoreConstant q K : ℝ)*(8+32*Real.exp 2) +
    historyRelativeRareCount A L m hm K z M u.1 (ss.map left) U (leftHistory ss b) +
    historyRelativeRareCount A L m hm K z M u.1 (ss.map right) V (rightHistory ss b)

theorem measurable_frozenContourScore (A L m : ℝ) (hm : 0 < m) (K : ℝ≥0) (z : UnitTorus) (M : ℝ)
    (ss : List PhysicalCoupledLocationStage) (U V : ScreeningPotentialSection ℝ)
    (q : ScreeningRadius) (v : ℝ≥0) :
    Measurable (frozenContourScore A L m hm K z M ss U V q v) := by
  let C (a : History ss) (t : ℝ) := |t| / (v : ℝ) +
    (physicalActivationScoreConstant q K : ℝ)*(8+32*Real.exp 2) +
    historyRelativeRareCount A L m hm K z M t (ss.map left) U (leftHistory ss a) +
    historyRelativeRareCount A L m hm K z M t (ss.map right) V (rightHistory ss a)
  have hC (a : History ss) : Measurable (C a) :=
    (((measurable_id.abs.div_const _).add measurable_const).add
      (measurable_historyRelativeRareCount A L m hm K z M (ss.map left) U (leftHistory ss a))).add
      (measurable_historyRelativeRareCount A L m hm K z M (ss.map right) V (rightHistory ss a))
  exact Complex.continuous_re.measurable.comp
    (measurable_realizedHistory_phase m hm ss U V (fun t a ↦ (C a t : ℂ))
      (fun a ↦ Complex.continuous_ofReal.measurable.comp (hC a)))

theorem frozenContourScore_nonneg (A L m : ℝ) (hm : 0 < m) (K : ℝ≥0) (z : UnitTorus) (M : ℝ)
    (ss : List PhysicalCoupledLocationStage) (U V : ScreeningPotentialSection ℝ)
    (q : ScreeningRadius) (v : ℝ≥0) (u : ℝ × HistoryMarks ss) :
    0 ≤ frozenContourScore A L m hm K z M ss U V q v u := by
  unfold frozenContourScore
  exact add_nonneg (add_nonneg (add_nonneg (div_nonneg (abs_nonneg _) v.coe_nonneg)
    (by positivity)) (historyRelativeRareCount_bounds A L m hm K z M u.1 (ss.map left) U _).1)
    (historyRelativeRareCount_bounds A L m hm K z M u.1 (ss.map right) V _).1

theorem integrable_frozenContourScore (A L m : ℝ) (hm : 0 < m) (K : ℝ≥0) (z : UnitTorus) (M : ℝ)
    (ss : List PhysicalCoupledLocationStage) (U V : ScreeningPotentialSection ℝ)
    (q : ScreeningRadius) (v : ℝ≥0) :
    Integrable (frozenContourScore A L m hm K z M ss U V q v)
      ((gaussianReal 0 v).prod (historyMarkLaw ss)) := by
  let μ := (gaussianReal 0 v).prod (historyMarkLaw ss)
  let Q₀ (ls : List ScreeningLocationStage) :=
    (ls.map fun a ↦ localStageScoreFactor a.radius K A L*(a.count : ℝ)).sum
  let Q := (physicalActivationScoreConstant q K : ℝ)*(8+32*Real.exp 2)+Q₀ (ss.map left)+Q₀ (ss.map right)
  let C := frozenContourScore A L m hm K z M ss U V q v
  have hAbs : Integrable (fun u : ℝ × HistoryMarks ss ↦ |u.1|) μ := by
    have h := integrable_abs_centeredGaussian v
    have hf : μ.map Prod.fst = gaussianReal 0 v := by simp [μ,Measure.map_fst_prod]
    rw [← hf] at h
    exact h.comp_measurable measurable_fst
  refine ((hAbs.div_const (v : ℝ)).add (integrable_const Q)).mono'
    (measurable_frozenContourScore A L m hm K z M ss U V q v).aestronglyMeasurable ?_
  exact ae_of_all _ fun u ↦ by
    rw [Real.norm_of_nonneg (frozenContourScore_nonneg A L m hm K z M ss U V q v u)]
    change C u ≤ |u.1| / (v : ℝ)+Q
    dsimp only [C,frozenContourScore,Q,Q₀]
    have h₀ := (historyRelativeRareCount_bounds A L m hm K z M u.1 (ss.map left) U
      (leftHistory ss (realizedHistory m hm u.1 u.1 ss U V u.2))).2
    have h₁ := (historyRelativeRareCount_bounds A L m hm K z M u.1 (ss.map right) V
      (rightHistory ss (realizedHistory m hm u.1 u.1 ss U V u.2))).2
    linarith only [h₀,h₁]

def frozenContourRare (m : ℝ) (hm : 0 < m) (ss : List PhysicalCoupledLocationStage)
    (s : PhysicalCoupledLocationStage) (U V : ScreeningPotentialSection ℝ) (x : UnitTorus) :
    Set (ℝ × HistoryMarks (ss++[s])) :=
  {u | u.1 ∈ physicalActivationScoreEvent m hm s.radius
    (rightFrozenPrefix m hm ss s V (realizedHistory m hm u.1 u.1 (ss++[s]) U V u.2)) x}

theorem measurableSet_frozenContourRare (m : ℝ) (hm : 0 < m) (ss : List PhysicalCoupledLocationStage)
    (s : PhysicalCoupledLocationStage) (U V : ScreeningPotentialSection ℝ) (x : UnitTorus) :
    MeasurableSet (frozenContourRare m hm ss s U V x) := by
  let P := rightFrozenPrefix m hm ss s V
  let F (a : History (ss++[s])) (t : ℝ) :=
    (physicalActivationScoreEvent m hm s.radius (P a) x).indicator (fun _ ↦ (1 : ℝ)) t
  have hF (a : History (ss++[s])) : Measurable (F a) :=
    measurable_const.indicator (measurableSet_physicalActivationScoreEvent m hm s.radius (P a) x)
  have hM : Measurable (fun u : ℝ × HistoryMarks (ss++[s]) ↦
      F (realizedHistory m hm u.1 u.1 (ss++[s]) U V u.2) u.1) :=
    Complex.continuous_re.measurable.comp
      (measurable_realizedHistory_phase m hm (ss++[s]) U V (fun t a ↦ (F a t : ℂ))
        (fun a ↦ Complex.continuous_ofReal.measurable.comp (hF a)))
  convert hM (measurableSet_singleton (1 : ℝ)) using 1
  ext u
  by_cases hu : u ∈ frozenContourRare m hm ss s U V x <;>
    simp [F,P,frozenContourRare] at hu ⊢

end PhysicalCoupledLocationStage
end
end FixedMass
