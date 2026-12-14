import FixedMass.PoissonCandidates
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! The uncovered-set error before the Poisson interpolation, v9, §10.2. -/

open MeasureTheory Set
open scoped BigOperators ENNReal NNReal

namespace FixedMass

variable {X J : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]

def hasUncoveredPoint (width : ℝ) : Set (CandidateConfiguration X) :=
  {w | ∃ x : X, ∀ j : Fin w.1, width / 8 < dist x (w.2 j)}

omit [MeasurableSpace X] [BorelSpace X] in
/-- It suffices that each ball of a finite net contains a candidate,
regardless of that candidate's activation decision. -/
theorem hasUncoveredPoint_subset_avoids (width : ℝ) (centres : J → X)
    (hNet : ∀ x : X, ∃ j, dist x (centres j) ≤ width / 16) :
    hasUncoveredPoint (X := X) width ⊆ ⋃ j, avoids (Metric.closedBall (centres j) (width / 16)) := by
  intro w hw
  obtain ⟨x, hx⟩ := hw
  obtain ⟨j, hj⟩ := hNet x
  refine mem_iUnion.mpr ⟨j, fun i hMem ↦ ?_⟩
  have hi := Metric.mem_closedBall.mp hMem
  have hDist := dist_triangle x (centres j) (w.2 i)
  rw [dist_comm (centres j)] at hDist
  linarith only [hx i, hi, hj, hDist]

theorem poissonCandidates_uncovered_le [Fintype J] (μ : Measure X) [IsProbabilityMeasure μ]
    (rate : ℝ≥0) (width : ℝ) (centres : J → X)
    (hNet : ∀ x : X, ∃ j, dist x (centres j) ≤ width / 16)
    {L c : ℝ}
    (hRate : ∀ j, c * L ^ 2 ≤ (rate : ℝ) * μ.real (Metric.closedBall (centres j) (width / 16))) :
    poissonCandidates μ rate (hasUncoveredPoint width) ≤
      (Fintype.card J : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(c * L ^ 2))) := by
  calc
    _ ≤ poissonCandidates μ rate (⋃ j, avoids (Metric.closedBall (centres j) (width / 16))) :=
      measure_mono (hasUncoveredPoint_subset_avoids width centres hNet)
    _ ≤ ∑ j : J, ENNReal.ofReal
        (Real.exp (-((rate : ℝ) * μ.real (Metric.closedBall (centres j) (width / 16))))) :=
      poissonCandidates_union_avoids_le μ rate _ (fun _ ↦ Metric.isClosed_closedBall.measurableSet)
    _ ≤ ∑ _j : J, ENNReal.ofReal (Real.exp (-(c * L ^ 2))) :=
      Finset.sum_le_sum fun j _ ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg (hRate j)))
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]

end FixedMass
