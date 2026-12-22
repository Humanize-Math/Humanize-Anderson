import PaperAlignment.FiniteSymbol
import PaperAlignment.FiniteRemainder
import PaperAlignment.FiniteFourierCutoff

/-! Spectral and complementary heat traces at a fixed positive time. -/
noncomputable section
namespace Critical.TwoLoop.Return.FinitePart
open Filter MeasureTheory Set Metric PAM4D FixedMass Modes
open scoped Topology ContDiff
set_option maxHeartbeats 650000
local notation "X" => Coordinates 4
local notation "P" => ℝ × X

variable (m : UnitTorusMollifier) {T t : ℝ} {Q : Entries}

def traceAt (u : P → ℝ) (Q : Entries) (t : ℝ) := ∫ p : X, term exponent u Q (t,p)

theorem slice_formula (a : ℝ → ℝ) (u : P → ℝ) (Q : Entries) (t : ℝ) :
    traceAt (fun z => a z.1 * u z) Q t = a t * traceAt u Q t := by
  simp only [traceAt,term_value,mul_assoc,integral_const_mul]

theorem trace_pair (hQ : Q ∈ interior) (ht : 0 < t) :
    traceAt (lo m) Q t + traceAt (hi m) Q t = lead Q * t⁻¹ := by
  let G := fun p : X => Real.exp (-t*matrixForm (Matrix.of Q) p)
  have he (p : X) : term exponent (lo m) Q (t,p) + term exponent (hi m) Q (t,p) = t * G p := by
    rw [term_value,term_value,lo,hi]
    unfold G
    ring
  obtain ⟨hg,hg'⟩ := gaussian hQ ht
  have hl : Integrable (fun p : X => term exponent (lo m) Q (t,p)) := by
    simp only [term_value,lo]
    refine (hg.const_mul t).mono' (Measurable.aestronglyMeasurable ?_) (.of_forall fun p => ?_)
    · have h := density_measurable m
      unfold matrixForm
      fun_prop
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg ht.le (density_nonneg m p)) (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right ht.le (density_le_one m p)) (Real.exp_pos _).le
  have hh : Integrable (fun p : X => term exponent (hi m) Q (t,p)) :=
    (hg.const_mul t |>.sub hl).congr (.of_forall fun p => sub_eq_iff_eq_add'.mpr (he p).symm)
  rw [traceAt,traceAt,← integral_add hl hh]
  simp_rw [he,integral_const_mul]
  unfold G
  rw [hg']
  field_simp
  ring

theorem low_time (hT : 1 ≤ T) (hQ : Q ∈ cube) :
    IntegrableOn (traceAt (lo m) Q) (Ioc 0 T) ∧
    laplace (loMeasure T) exponent (lo m) Q = ∫ t in Ioc 0 T, traceAt (lo m) Q t := by
  have hi := (low_budget m hT).finite (low_order m T) hQ
  unfold loMeasure at hi
  exact ⟨hi.integral_prod_left,integral_prod _ hi⟩

theorem high_time (hT : 1 ≤ T) (hQ : Q ∈ cube) :
    IntegrableOn (traceAt (hi m) Q) (Ioi T) ∧
    laplace (hiMeasure T) exponent (hi m) Q = ∫ t in Ioi T, traceAt (hi m) Q t := by
  have h := (high_budget m hT).finite (high_order m hT) hQ
  unfold hiMeasure at h
  exact ⟨h.integral_prod_left,integral_prod _ h⟩

theorem cutoff_time (hT : 1 ≤ T) (hQ : Q ∈ cube) :
    clipped m T Q = ∫ t in Ioc 0 (2*T), cap T t * traceAt (lo m) Q t := by
  have h := clipped_integrable m hT hQ
  unfold loMeasure at h
  simp_rw [← slice_formula]
  exact integral_prod _ h

theorem tail_time (hT : 1 ≤ T) (hQ : Q ∈ cube) :
    tail m T Q = ∫ t in Ioi T, (1-cap T t) * traceAt (hi m) Q t := by
  have h := (high_budget m hT).finite (tail_order m hT) hQ
  unfold hiMeasure at h
  simp_rw [← slice_formula (fun t => 1-cap T t)]
  exact integral_prod _ h

end Critical.TwoLoop.Return.FinitePart
