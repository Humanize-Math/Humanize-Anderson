import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace PAM4D

open scoped NNReal
open MeasureTheory

/-- Existence and uniqueness in the manuscript's closed mass ball. The
derivative hypotheses are supplied by the preceding Ward estimates. -/
theorem massCoordinate_existsUnique (C : ℂ → ℂ) (z : ℂ) (η : ℝ≥0)
    (hη : (η : ℝ) < 1 / 2)
    (hentry : ‖C 1 - C (1 + z)‖ ≤ (η : ℝ) * ‖z‖)
    (hdiff : ∀ m ∈ Metric.closedBall (1 + z) (2 * (η : ℝ) * ‖z‖), DifferentiableAt ℂ C m)
    (hderiv : ∀ m ∈ Metric.closedBall (1 + z) (2 * (η : ℝ) * ‖z‖), ‖deriv C m‖ ≤ (η : ℝ)) :
    ∃! m : ℂ, m ∈ Metric.closedBall (1 + z) (2 * (η : ℝ) * ‖z‖) ∧
      m + C m = 1 + z + C 1 := by
  let r : ℝ := 2 * (η : ℝ) * ‖z‖
  let s := Metric.closedBall (1 + z) r
  let f : ℂ → ℂ := fun m => 1 + z + (C 1 - C m)
  have hr : 0 ≤ r := by positivity
  have hcenter : 1 + z ∈ s := Metric.mem_closedBall_self hr
  have hLip {a b : ℂ} (ha : a ∈ s) (hb : b ∈ s) : ‖C a - C b‖ ≤ (η : ℝ) * ‖a - b‖ :=
    Convex.norm_image_sub_le_of_norm_deriv_le hdiff hderiv (convex_closedBall (1 + z) r) hb ha
  have hdist {a b : ℂ} (ha : a ∈ s) (hb : b ∈ s) : dist (f a) (f b) ≤ (η : ℝ) * dist a b := by
    rw [dist_eq_norm, dist_eq_norm]
    convert hLip hb ha using 1
    · congr 1
      unfold f
      ring
    · rw [norm_sub_rev]
  have hmaps : Set.MapsTo f s s := by
    intro a ha
    have hfa : ‖C (1 + z) - C a‖ ≤ (η : ℝ) * r := by
      exact (hLip hcenter ha).trans (mul_le_mul_of_nonneg_left
        (by simpa only [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using ha) η.2)
    rw [Metric.mem_closedBall, dist_eq_norm]
    change ‖1 + z + (C 1 - C a) - (1 + z)‖ ≤ r
    have hid : 1 + z + (C 1 - C a) - (1 + z) =
        (C 1 - C (1 + z)) + (C (1 + z) - C a) := by ring
    rw [hid]
    refine (norm_add_le _ _).trans ((add_le_add hentry hfa).trans ?_)
    dsimp [r]
    have hsmall : 2 * (η : ℝ) ≤ 1 := by linarith
    have hbound := mul_le_mul_of_nonneg_right hsmall (mul_nonneg η.2 (norm_nonneg z))
    linarith only [show (η : ℝ) * (2 * (η : ℝ) * ‖z‖) ≤ (η : ℝ) * ‖z‖ by
      simpa only [one_mul, mul_left_comm (↑η : ℝ) 2, ← mul_assoc] using hbound]
  have hcontract : ContractingWith η (hmaps.restrict f s s) := by
    refine ⟨?_, LipschitzWith.of_dist_le_mul ?_⟩
    · exact_mod_cast hη.trans (by norm_num : (1 / 2 : ℝ) < 1)
    · intro a b
      exact hdist a.2 b.2
  obtain ⟨m, hm, hfix, _, _⟩ := ContractingWith.exists_fixedPoint'
    (Metric.isClosed_closedBall.isComplete : IsComplete s) hmaps hcontract hcenter (edist_ne_top _ _)
  have hfixed : f m = m := hfix
  refine ⟨m, ⟨hm, ?_⟩, ?_⟩
  · unfold f at hfixed
    linear_combination -hfixed
  · intro a ha
    have hfa : f a = a := by
      unfold f
      linear_combination -ha.2
    have h := hdist ha.1 hm
    rw [hfa, hfixed] at h
    have hz : dist a m = 0 := by
      nlinarith only [h, dist_nonneg (x := a) (y := m),
        mul_nonneg (show 0 ≤ 1 / 2 - (η : ℝ) by linarith) (dist_nonneg (x := a) (y := m))]
    exact dist_eq_zero.1 hz

/-- Quantitative comparison of the nonlinear mass with the affine mass
`1 + z / β`. The rate hypothesis is only needed on the segment in the right half-plane. -/
theorem massCoordinate_error {C : ℂ → ℂ} {m z : ℂ} {β η K : ℝ}
    (hβ : 0 < β) (hK : 0 ≤ K) (hz : 0 ≤ z.re)
    (hm : m + C m = 1 + z + C 1)
    (hLip : ‖C m - C (1 + z / (β : ℂ))‖ ≤ η * ‖m - (1 + z / (β : ℂ))‖)
    (hdiff : ∀ u : ℂ, 1 ≤ u.re → DifferentiableAt ℂ C u)
    (hRate : ∀ u : ℂ, 1 ≤ u.re → ‖1 + deriv C u - (β : ℂ)‖ ≤ K * (1 + ‖u‖)) :
    (1 - η) * ‖m - (1 + z / (β : ℂ))‖ ≤ K * (2 + ‖z‖ / β) * (‖z‖ / β) := by
  let w : ℂ := 1 + z / (β : ℂ)
  let s : Set ℂ := {u | 1 ≤ u.re} ∩ Metric.closedBall 0 (1 + ‖z‖ / β)
  let F : ℂ → ℂ := fun u => u + C u - (1 + C 1) - (β : ℂ) * (u - 1)
  have hβC : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
  have hzβ : ‖z / (β : ℂ)‖ = ‖z‖ / β := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hβ]
  have hconvex : Convex ℝ s := by
    refine Convex.inter ?_ (convex_closedBall 0 _)
    intro u hu v hv a b ha hb hab
    change 1 ≤ (a • u + b • v).re
    change 1 ≤ u.re at hu
    change 1 ≤ v.re at hv
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    nlinarith only [hab, mul_nonneg ha (sub_nonneg.mpr hu), mul_nonneg hb (sub_nonneg.mpr hv)]
  have h1s : (1 : ℂ) ∈ s := by
    refine ⟨by simp, ?_⟩
    simpa [Metric.mem_closedBall, dist_eq_norm] using (show 0 ≤ ‖z‖ / β by positivity)
  have hws : w ∈ s := by
    refine ⟨?_, ?_⟩
    · change 1 ≤ (1 + z / (β : ℂ)).re
      rw [Complex.add_re, Complex.one_re, Complex.div_ofReal_re]
      linarith only [div_nonneg hz hβ.le]
    · rw [Metric.mem_closedBall, dist_zero_right]
      exact (norm_add_le _ _).trans_eq (by rw [norm_one, hzβ])
  have hD (u : ℂ) (hu : u ∈ s) : HasDerivAt F (1 + deriv C u - (β : ℂ)) u := by
    have h := (hasDerivAt_id u).add (hdiff u hu.1).hasDerivAt
    simpa [F] using (h.sub_const (1 + C 1)).sub (((hasDerivAt_id u).sub_const 1).const_mul (β : ℂ))
  have hbound (u : ℂ) (hu : u ∈ s) : ‖1 + deriv C u - (β : ℂ)‖ ≤ K * (2 + ‖z‖ / β) := by
    have huNorm := hu.2
    rw [Metric.mem_closedBall, dist_zero_right] at huNorm
    exact (hRate u hu.1).trans (mul_le_mul_of_nonneg_left (by linarith) hK)
  have hMVT := hconvex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hu => (hD u hu).hasDerivWithinAt) hbound h1s hws
  have hF1 : F 1 = 0 := by simp [F]
  have hw1 : w - 1 = z / (β : ℂ) := by unfold w; ring
  have hFw : F w = -((m - w) + (C m - C w)) := by
    unfold F
    rw [hw1]
    have hmul : (β : ℂ) * (z / (β : ℂ)) = z := by field_simp
    rw [hmul]
    linear_combination hm
  rw [hF1, sub_zero, hw1, hzβ, hFw, norm_neg] at hMVT
  have htri := norm_sub_le ((m - w) + (C m - C w)) (C m - C w)
  rw [add_sub_cancel_right] at htri
  nlinarith only [htri, hLip, hMVT]

private theorem affineMass_denominator {z : ℂ} {β a : ℝ} (hβ : β ≠ 0) :
    (β : ℂ) * (1 + z / (β : ℂ) + (a : ℂ)) = z + (β : ℂ) * (1 + (a : ℂ)) := by
  have hβC : (β : ℂ) ≠ 0 := by exact_mod_cast hβ
  field_simp [hβC]
  ring

private theorem negative_affineMass_re {z : ℂ} {β a : ℝ}
    (hz : 0 ≤ z.re) (hβ : 0 < β) (ha : 0 ≤ a) :
    (-(z + (β : ℂ) * (1 + (a : ℂ)))).re < 0 := by
  simp only [Complex.neg_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.one_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  nlinarith only [hz, hβ, mul_nonneg hβ.le ha]

/-- Laplace transform of a deterministic centered heat mode. Here `a` is
the nonnegative eigenvalue of `-Δ`. The prefactor `β` yields the affine-mass
Green multiplier rather than an additional constant. -/
theorem heatCenter_laplaceMode {z : ℂ} {β a : ℝ}
    (hz : 0 ≤ z.re) (hβ : 0 < β) (ha : 0 ≤ a) :
    (∫ t in Set.Ioi (0 : ℝ), (β : ℂ) * Complex.exp (-(z + (β : ℂ) * (1 + (a : ℂ))) * t)) =
      (1 + z / (β : ℂ) + (a : ℂ))⁻¹ := by
  rw [integral_const_mul, integral_exp_mul_complex_Ioi (negative_affineMass_re hz hβ ha),
    Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  rw [← affineMass_denominator hβ.ne', neg_div_neg_eq, one_div, mul_inv]
  have hβC : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
  rw [← mul_assoc, mul_inv_cancel₀ hβC, one_mul]

/-- The two heat factors in the random limit each supply one inverse `β`.
In independent positive time variables, their joint Laplace transform is
exactly the pair of affine resolvent multipliers with the paper's `β⁻²`. -/
theorem heatFluctuation_laplaceMode {z : ℂ} {β a b : ℝ}
    (hz : 0 ≤ z.re) (hβ : 0 < β) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∫ u in Set.Ioi (0 : ℝ), ∫ v in Set.Ioi (0 : ℝ),
      Complex.exp (-(z + (β : ℂ) * (1 + (a : ℂ))) * u) *
        Complex.exp (-(z + (β : ℂ) * (1 + (b : ℂ))) * v)) =
      (β : ℂ)⁻¹ ^ 2 * (1 + z / (β : ℂ) + (a : ℂ))⁻¹ *
        (1 + z / (β : ℂ) + (b : ℂ))⁻¹ := by
  simp_rw [integral_const_mul, integral_exp_mul_complex_Ioi (negative_affineMass_re hz hβ hb),
    Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  rw [integral_mul_const, integral_exp_mul_complex_Ioi (negative_affineMass_re hz hβ ha),
    Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  rw [← affineMass_denominator (a := a) hβ.ne', ← affineMass_denominator (a := b) hβ.ne']
  simp only [neg_div_neg_eq, one_div, mul_inv]
  ring

end PAM4D
