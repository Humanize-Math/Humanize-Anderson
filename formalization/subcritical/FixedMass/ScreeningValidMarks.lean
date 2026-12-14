import FixedMass.PoissonCandidateSymmetry
import FixedMass.ScreeningPhysicalProperties

/-! Total representatives with valid marks for deterministic gap
estimates. The representative agrees almost surely with the original
physical marked Poisson experiment. -/

open Filter Function MeasureTheory PAM4D Set

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def validMarkedCandidates : UnitTorusCandidate → UnitTorusCandidate :=
  mapCandidates (fun p ↦ (p.1, max 0 (min 1 p.2)))

theorem measurable_validMarkedCandidates : Measurable validMarkedCandidates :=
  measurable_mapCandidates (measurable_fst.prodMk (measurable_const.max (measurable_const.min measurable_snd)))

theorem validMarkedCandidates_mark_mem (w : UnitTorusCandidate) (j : Fin (validMarkedCandidates w).1) :
    ((validMarkedCandidates w).2 j).2 ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem validMarkedCandidates_eq (w : UnitTorusCandidate)
    (hw : ∀ j : Fin w.1, (w.2 j).2 ∈ Icc (0 : ℝ) 1) : validMarkedCandidates w = w := by
  have h : (fun j : Fin w.1 ↦ ((w.2 j).1, max 0 (min 1 (w.2 j).2))) = w.2 := by
    funext j
    rw [min_eq_right (hw j).2, max_eq_right (hw j).1]
  change candidateMk w.1 _ = w
  rw [h]
  rfl

theorem ae_validMarkedCandidates_eq (r : NNReal) :
    validMarkedCandidates =ᵐ[poissonCandidates unitTorusMarkedCentreLaw r] id :=
  (poissonCandidates_unitTorus_marks_mem r).mono fun w hw ↦ validMarkedCandidates_eq w hw

variable {Ω : Type*} [MeasurableSpace Ω]

def validScreeningSample {n : ℕ} (p : Ω × (Fin n → UnitTorusCandidate)) : Ω × (Fin n → UnitTorusCandidate) :=
  (p.1, fun i ↦ validMarkedCandidates (p.2 i))

theorem measurable_validScreeningSample {n : ℕ} :
    Measurable (validScreeningSample : Ω × (Fin n → UnitTorusCandidate) → Ω × (Fin n → UnitTorusCandidate)) :=
  measurable_fst.prodMk (measurable_pi_lambda _ fun i ↦ measurable_validMarkedCandidates.comp
    ((measurable_pi_apply i).comp measurable_snd))

theorem ae_validScreeningSample_eq (P : Measure Ω) [IsProbabilityMeasure P] (L : ℝ)
    {n : ℕ} (q : Fin n → ScreeningRadius) : validScreeningSample =ᵐ[physicalScreeningProductLaw P L q] id := by
  filter_upwards [physicalScreeningProductLaw_marks_mem P L q] with p hp
  exact Prod.ext rfl (funext fun i ↦ validMarkedCandidates_eq (p.2 i) (hp i))

theorem measurePreserving_validScreeningSample (P : Measure Ω) [IsProbabilityMeasure P] (L : ℝ)
    {n : ℕ} (q : Fin n → ScreeningRadius) :
    MeasurePreserving validScreeningSample (physicalScreeningProductLaw P L q) (physicalScreeningProductLaw P L q) :=
  ⟨measurable_validScreeningSample, (Measure.map_congr (ae_validScreeningSample_eq P L q)).trans Measure.map_id⟩

theorem operator_physicalScreeningOnProduct_valid_ae_eq (P : Measure Ω) [IsProbabilityMeasure P] (L m : ℝ)
    (hm : 0 < m) (U : ScreeningPotentialSection Ω) {n : ℕ} (q : Fin n → ScreeningRadius) :
    let V := physicalScreeningOnProduct m hm U q
    V.operator ∘ validScreeningSample =ᵐ[physicalScreeningProductLaw P L q] V.operator := by
  intro V
  filter_upwards [ae_validScreeningSample_eq P L q] with p hp
  exact congrArg V.operator hp

end FixedMass
