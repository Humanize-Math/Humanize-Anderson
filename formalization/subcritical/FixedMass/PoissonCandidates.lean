import Mathlib.Probability.Distributions.Poisson
import Mathlib.MeasureTheory.Constructions.Pi

/-! Finite-volume Poisson configurations for the candidate centres of
v9, §2.1. The location law can include the independent uniform marks. -/

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

noncomputable section
namespace FixedMass

abbrev CandidateConfiguration (X : Type*) := Σ n : ℕ, Fin n → X

variable {X : Type*} [MeasurableSpace X]

def candidateMk (n : ℕ) (u : Fin n → X) : CandidateConfiguration X :=
  ⟨n, u⟩

theorem measurable_candidate_mk (n : ℕ) :
    Measurable (candidateMk (X := X) n) := by
  intro S hS
  exact MeasurableSpace.measurableSet_iInf.mp hS n

/-- First draw the Poisson total number of centres, then draw that
number of independent locations with law `μ`. -/
def poissonCandidates (μ : Measure X) [IsProbabilityMeasure μ] (r : ℝ≥0) :
    Measure (CandidateConfiguration X) :=
  Measure.sum fun n : ℕ ↦
    (poissonPMF r n) • ((Measure.pi (fun _ : Fin n ↦ μ)).map (candidateMk n))

instance poissonCandidates_isProbabilityMeasure (μ : Measure X) [IsProbabilityMeasure μ]
    (r : ℝ≥0) : IsProbabilityMeasure (poissonCandidates μ r) where
  measure_univ := by
    unfold poissonCandidates
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp [Measure.smul_apply, Measure.map_apply (measurable_candidate_mk _)
      MeasurableSet.univ, (poissonPMF r).tsum_coe]

def avoids (B : Set X) : Set (CandidateConfiguration X) :=
  {w | ∀ j : Fin w.1, w.2 j ∉ B}

omit [MeasurableSpace X] in
private theorem preimage_avoids (B : Set X) (n : ℕ) :
    candidateMk n ⁻¹' avoids B =
      Set.pi Set.univ (fun _ ↦ Bᶜ) := by
  ext w
  simp [avoids, candidateMk, Set.mem_pi]

theorem measurableSet_avoids {B : Set X} (hB : MeasurableSet B) : MeasurableSet (avoids B) := by
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro n
  change MeasurableSet (candidateMk n ⁻¹' avoids B)
  rw [preimage_avoids]
  exact MeasurableSet.pi Set.countable_univ fun _ _ ↦ hB.compl

private theorem measure_pi_avoid (μ : Measure X) [IsProbabilityMeasure μ] {B : Set X}
    (n : ℕ) :
    Measure.pi (fun _ : Fin n ↦ μ) (Set.pi univ (fun _ ↦ Bᶜ)) = μ Bᶜ ^ n := by
  rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem poisson_void_series (r : ℝ≥0) {q : ℝ} (hq : 0 ≤ q) :
    ∑' n, poissonPMF r n * (ENNReal.ofReal q) ^ n =
      ENNReal.ofReal (Real.exp ((r : ℝ) * (q - 1))) := by
  have hsum : HasSum (fun n : ℕ ↦ poissonPMFReal r n * q ^ n)
      (Real.exp ((r : ℝ) * (q - 1))) := by
    have h := (NormedSpace.expSeries_div_hasSum_exp ℝ ((r : ℝ) * q)).mul_left
      (Real.exp (-(r : ℝ)))
    rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add,
      show -(r : ℝ) + (r : ℝ) * q = (r : ℝ) * (q - 1) by ring] at h
    convert h using 1
    funext n
    simp only [poissonPMFReal, mul_pow]
    ring
  rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
    (fun n ↦ mul_nonneg poissonPMFReal_nonneg (pow_nonneg hq _)) hsum.summable]
  apply tsum_congr
  intro n
  rw [poissonPMF, ENNReal.ofReal_mul poissonPMFReal_nonneg, ENNReal.ofReal_pow hq]
  rfl

/-- The exact empty-set probability used to control uncovered cubes. -/
theorem poissonCandidates_avoids (μ : Measure X) [IsProbabilityMeasure μ]
    (r : ℝ≥0) {B : Set X} (hB : MeasurableSet B) :
    poissonCandidates μ r (avoids B) = ENNReal.ofReal (Real.exp (-((r : ℝ) * μ.real B))) := by
  unfold poissonCandidates
  rw [Measure.sum_apply _ (measurableSet_avoids hB)]
  have hSum : (∑' n, (poissonPMF r n •
        (Measure.pi (fun _ : Fin n ↦ μ)).map (candidateMk n)) (avoids B)) =
      ∑' n, poissonPMF r n * (μ Bᶜ) ^ n := by
    apply tsum_congr
    intro n
    rw [Measure.smul_apply, Measure.map_apply (measurable_candidate_mk n) (measurableSet_avoids hB),
      preimage_avoids, measure_pi_avoid, smul_eq_mul]
  rw [hSum, ← ENNReal.ofReal_toReal (measure_ne_top μ _),
    poisson_void_series r ENNReal.toReal_nonneg, Measure.real_def,
    measure_compl hB (measure_ne_top μ _), measure_univ,
    ENNReal.toReal_sub_of_le (prob_le_one (μ := μ)) ENNReal.one_ne_top,
    ENNReal.toReal_one]
  congr 2
  ring

/-- Finite union of empty events, including the case of cells with
different volumes. -/
theorem poissonCandidates_union_avoids_le {J : Type*} [Fintype J] (μ : Measure X)
    [IsProbabilityMeasure μ] (r : ℝ≥0) (B : J → Set X) (hB : ∀ j, MeasurableSet (B j)) :
    poissonCandidates μ r (⋃ j, avoids (B j)) ≤
      ∑ j, ENNReal.ofReal (Real.exp (-((r : ℝ) * μ.real (B j)))) :=
  (measure_iUnion_fintype_le _ _).trans_eq <|
    Finset.sum_congr rfl fun j _ ↦ poissonCandidates_avoids μ r (hB j)

/-- Insertion into a measurable region occurs with probability at
most its intensity. This applies to the joint location/mark region. -/
theorem poissonCandidates_hits_le (μ : Measure X) [IsProbabilityMeasure μ]
    (r : ℝ≥0) {B : Set X} (hB : MeasurableSet B) :
    poissonCandidates μ r {w | ∃ j : Fin w.1, w.2 j ∈ B} ≤ (r : ℝ≥0∞) * μ B := by
  have hSet : {w : CandidateConfiguration X | ∃ j : Fin w.1, w.2 j ∈ B} =
      (avoids B)ᶜ := by
    ext w
    simp [avoids, not_forall]
  rw [hSet, measure_compl (measurableSet_avoids hB) (measure_ne_top _ _), measure_univ,
    poissonCandidates_avoids μ r hB]
  let a := (r : ℝ) * μ.real B
  have ha : 0 ≤ a := by
    exact mul_nonneg r.coe_nonneg ENNReal.toReal_nonneg
  rw [show -(↑r * μ.real B) = -a from rfl, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub]
  · have hReal : ENNReal.ofReal a = (r : ℝ≥0∞) * μ B := by
      rw [show a = (r : ℝ) * μ.real B from rfl, ENNReal.ofReal_mul r.coe_nonneg,
        ENNReal.ofReal_coe_nnreal, Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
    rw [← hReal]
    apply ENNReal.ofReal_le_ofReal
    linarith only [Real.add_one_le_exp (-a)]
  · linarith only [Real.exp_pos (-a)]

end FixedMass
