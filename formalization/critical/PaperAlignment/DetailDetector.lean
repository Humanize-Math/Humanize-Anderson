import Critical.Escape
import PaperAlignment.VaryEndpointScore

/-! Quantitative inequalities used in Appendices E, G and H. -/
noncomputable section
namespace Critical
open PAM4D FixedMass MeasureTheory
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 600000

theorem detector_comparison (μ : Law) {δ : ℝ} (hd : 0 < δ) :
    score μ ≤ δ + (μ : Measure Fourier).real {x | δ ≤ ‖to94 x‖} ∧
    (μ : Measure Fourier).real {x | δ ≤ ‖to94 x‖} ≤ (1+δ)*score μ/δ := by
  refine ⟨VaryEndpoint.score_bound μ hd,?_⟩
  let d := δ / (1 + δ)
  have hp : 0 < d := by unfold d; positivity
  have hs : {x : Fourier | δ ≤ ‖to94 x‖} ⊆ {x | d ≤ detector x} := by
    intro x hx
    change δ ≤ ‖to94 x‖ at hx
    change δ / (1 + δ) ≤ ‖to94 x‖ / (1 + ‖to94 x‖)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  rw [show (1+δ)*score μ/δ = score μ/d by unfold d; field_simp; ring, le_div_iff₀ hp, mul_comm]
  exact (mul_le_mul_of_nonneg_left (measureReal_mono hs) hp.le).trans
    (mul_meas_ge_le_integral_of_nonneg (.of_forall detector_nonneg) (detector_integrable μ) d)

/-- Undo the division by the half-height mass. -/
theorem Profile.zero_first_moment {P : ℝ → ℝ} (h : Profile P) (hc : center P = 0) :
    Integrable (weight P) ∧ Integrable (fun x => x * weight P x) ∧
    0 < (∫ x, weight P x) ∧ (∫ x, x * weight P x) = 0 := by
  exact ⟨h.integrable_weight,h.integrable_moment,h.mass_pos,
    (div_eq_zero_iff.mp hc).resolve_right h.mass_pos.ne'⟩

/-- This is the intermediate inequality before the final detector
bound, including the case in which the second moment vanishes. -/
theorem ProbeMoments.square_comparison {W : Type*} [MeasurableSpace W]
    {P : Measure W} [IsProbabilityMeasure P] {q : W → ℝ} {r C : ℝ}
    (h : ProbeMoments P q r C) (hq : Measurable q) :
    let A := ∫ w, q w ^ 2 ∂P
    A^2 ≤ (∫ w, quadraticDetector (q w) ∂P) * (A + C*A^2) := by
  let A := ∫ w, q w^2 ∂P
  let B := ∫ w, quadraticDetector (q w) ∂P
  let t := 1 + C*A
  have ha : 0 ≤ A := (sq_nonneg _).trans h.dominates
  have hi : Integrable (fun w => quadraticDetector (q w)) P :=
    (integrable_const (1 : ℝ)).mono' (quadraticDetector_measurable.comp hq).aestronglyMeasurable
      (.of_forall fun _ => quadraticDetector_bound _)
  have point (y : ℝ) : 2*t * y^2 ≤ t^2 * quadraticDetector y + y^2 + y^4 := by
    unfold quadraticDetector
    field_simp
    rw [le_div_iff₀ (by positivity)]
    linarith only [mul_nonneg (sq_nonneg y) (sq_nonneg (t - (1 + y^2)))]
  have he : (∫ w, 2*t * q w^2 ∂P) ≤ ∫ w, t^2 * quadraticDetector (q w) + q w^2 + q w^4 ∂P :=
    integral_mono (h.second.const_mul _) (((hi.const_mul _).add h.second).add h.fourth)
      (fun w => point (q w))
  have hi' : Integrable (fun w => t^2 * quadraticDetector (q w) + q w^2) P :=
    (hi.const_mul _).add h.second
  rw [integral_const_mul, integral_add hi' h.fourth, integral_add (hi.const_mul _) h.second,
    integral_const_mul] at he
  change 2*t * A ≤ t^2 * B + A + (∫ w, q w^4 ∂P) at he
  have h₄ : (∫ w, q w^4 ∂P) ≤ C*A^2 := h.hypercontractive
  change A^2 ≤ B * (A+C*A^2)
  rcases ha.eq_or_lt with hz | hp
  · rw [← hz]; ring_nf; exact le_rfl
  have ht : 0 < t := by
    have hu := (integral_nonneg (μ := P) (fun w => show 0 ≤ q w^4 by positivity)).trans h₄
    have hc : 0 ≤ C := nonneg_of_mul_nonneg_left hu (by positivity)
    unfold t
    positivity
  have hs : A ≤ t*B := by
    apply le_of_mul_le_mul_left _ ht
    unfold t at he ⊢
    linarith only [he,h₄]
  unfold t at hs
  linarith only [mul_le_mul_of_nonneg_left hs ha]

end Critical
