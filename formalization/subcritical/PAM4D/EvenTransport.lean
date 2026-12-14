import PAM4D.EndpointSmoothing

/-!
# Even complementary profile transport

An even zero-mass profile tests the actual relative heat density through
its centered second difference. The weighted integral of that difference
is the spatial estimate needed for the gain between heat radii.
-/

open Filter MeasureTheory

noncomputable section

namespace PAM4D

variable {n : ℕ} (L : ℝ) [Fact (0 < L)]

private abbrev RelativeTorus (n : ℕ) (L : ℝ) := Fin n → PAMTorus L

private theorem relativeTorus_negPreserving :
    MeasurePreserving (fun x : RelativeTorus n L ↦ -x) volume volume :=
  volume_preserving_pi fun _ ↦
    volume_preserving_pi fun _ ↦ Measure.measurePreserving_neg (volume : Measure (AddCircle L))

set_option maxHeartbeats 600000 in
/-- Averaging transport over simultaneous reflection cancels the zeroth
and first order spatial terms in the actual relative heat convolution. -/
theorem compactRelativeSmoothing4_even_zeroMass {t : ℝ} (ht : 0 < t)
    {f : RelativeTorus n L → ℂ} (hf : Integrable f) (hEven : ∀ z, f (-z) = f z)
    (hMass : (∫ z, f z) = 0) (x : RelativeTorus n L) :
    compactRelativeSmoothing4 L t f x =
      (1 / 2 : ℂ) * ∫ z,
        ((compactDiagonalProfile4 L t (x - z) : ℂ) +
          (compactDiagonalProfile4 L t (x + z) : ℂ) -
          2 * (compactDiagonalProfile4 L t x : ℂ)) * f z := by
  let Z := RelativeTorus n L
  let q (x : Z) := (compactDiagonalProfile4 L t x : ℂ)
  let qsub (z : Z) := q (x - z) * f z
  let qadd (z : Z) := q (x + z) * f z
  have hq : Measurable q := Complex.continuous_ofReal.measurable.comp
    (compactDiagonalProfile4_measurable L t)
  obtain ⟨C, hC⟩ := compactDiagonalProfile4_bounded (n := n) L ht
  have hsub : Integrable qsub := by
    apply (hf.norm.const_mul C).mono'
    · exact (hq.comp (measurable_const.sub measurable_id)).aestronglyMeasurable.mul hf.aestronglyMeasurable
    · exact Eventually.of_forall fun z ↦ by
        simpa only [qsub, norm_mul] using mul_le_mul_of_nonneg_right (hC (x - z)) (norm_nonneg _)
  have hPreserving := relativeTorus_negPreserving (n := n) L
  have hcomp (z : Z) : qsub (-z) = qadd z := by simp only [qsub, qadd, sub_neg_eq_add, hEven]
  have hadd : Integrable qadd := by
    have h := (hPreserving.integrable_comp hsub.aestronglyMeasurable).mpr hsub
    rw [show (qsub ∘ fun z ↦ -z) = qadd from funext hcomp] at h
    exact h
  have hEq : (∫ z, qadd z) = ∫ z, qsub z := by
    have hStrong : AEStronglyMeasurable qsub ((volume : Measure Z).map fun z ↦ -z) :=
      hPreserving.map_eq.symm ▸ hsub.aestronglyMeasurable
    have h := integral_map hPreserving.measurable.aemeasurable hStrong
    rwa [hPreserving.map_eq, funext hcomp, eq_comm] at h
  have hc : Integrable (fun z ↦ (2 * q x) * f z) := hf.const_mul _
  change (∫ z, qsub z) = (1 / 2 : ℂ) * ∫ z, (q (x - z) + q (x + z) - 2 * q x) * f z
  have hlin : (∫ z, (q (x - z) + q (x + z) - 2 * q x) * f z) =
      ((∫ z, qsub z) + ∫ z, qadd z) - ∫ z, (2 * q x) * f z := by
    simp only [add_mul, sub_mul]
    change (∫ z : Z, qsub z + qadd z - (2 * q x) * f z) = _
    simpa only [Pi.add_apply, integral_add hsub hadd] using integral_sub (hsub.add hadd) hc
  rw [hlin, hEq, integral_const_mul, hMass, mul_zero, sub_zero]
  ring

/-- Transfer the weighted centered-difference bound for the relative
heat density to the smoothed complementary profile by Fubini. -/
theorem compactRelativeSmoothing4_even_zeroMass_weighted {t C : ℝ} (ht : 0 < t)
    {f : RelativeTorus n L → ℂ} (hf : Integrable f) (hfm : Measurable f)
    (hEven : ∀ z, f (-z) = f z)
    (hMass : (∫ z, f z) = 0)
    {w W : RelativeTorus n L → ℝ} (hw : Measurable w) (hw₀ : ∀ z, 0 ≤ w z)
    {B : ℝ} (hB : ∀ z, w z ≤ B) (hW : Integrable (fun z ↦ W z * ‖f z‖))
    (hDiff : ∀ z, (∫ x, w x * ‖(compactDiagonalProfile4 L t (x - z) : ℂ) +
        (compactDiagonalProfile4 L t (x + z) : ℂ) - 2 * (compactDiagonalProfile4 L t x : ℂ)‖)
      ≤ C * W z) :
    (∫ x, w x * ‖compactRelativeSmoothing4 L t f x‖) ≤
      (C / 2) * ∫ z, W z * ‖f z‖ := by
  let Z := RelativeTorus n L
  let q (x : Z) := (compactDiagonalProfile4 L t x : ℂ)
  let d (x z : Z) := q (x - z) + q (x + z) - 2 * q x
  let g (p : Z × Z) := w p.1 * (‖d p.1 p.2‖ * ‖f p.2‖)
  have hq : Measurable q := Complex.continuous_ofReal.measurable.comp
    (compactDiagonalProfile4_measurable L t)
  have hMeas : Measurable (fun p : Z × Z ↦ d p.1 p.2) :=
    ((hq.comp (measurable_fst.sub measurable_snd)).add (hq.comp (measurable_fst.add measurable_snd))).sub
      (measurable_const.mul (hq.comp measurable_fst))
  have hfa : AEStronglyMeasurable (fun p : Z × Z ↦ f p.2)
      ((volume : Measure Z).prod volume) :=
    (hfm.comp measurable_snd).aestronglyMeasurable
  obtain ⟨K, hK⟩ := compactDiagonalProfile4_bounded (n := n) L ht
  have hK₀ : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  have hBd (x z : Z) : ‖d x z‖ ≤ 4 * K := by
    have h := (norm_sub_le (q (x - z) + q (x + z)) (2 * q x)).trans
      (add_le_add_right ((norm_add_le _ _).trans (add_le_add (hK _) (hK _))) _)
    rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by simp] at h
    linarith [mul_le_mul_of_nonneg_left (hK x) (by norm_num : (0 : ℝ) ≤ 2)]
  have hI : Integrable g ((volume : Measure Z).prod volume) := by
    have hh : Integrable (fun p : Z × Z ↦ (B * (4 * K)) * ‖f p.2‖)
        ((volume : Measure Z).prod volume) :=
      (integrable_const (1 : ℝ) |>.mul_prod hf.norm |>.const_mul (B * (4 * K))).congr
        (.of_forall fun _ ↦ by simp)
    apply hh.mono' ((hw.comp measurable_fst).aestronglyMeasurable.mul
      (hMeas.norm.aestronglyMeasurable.mul hfa.norm))
    refine .of_forall fun p ↦ ?_
    change ‖g p‖ ≤ _
    rw [Real.norm_of_nonneg (show 0 ≤ g p from mul_nonneg (hw₀ _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))]
    dsimp [g]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (hB _) (hBd _ _) (norm_nonneg _)
      ((hw₀ 0).trans (hB 0))) (norm_nonneg _)
  have hS (x : Z) : w x * ‖compactRelativeSmoothing4 L t f x‖ ≤ (1 / 2 : ℝ) * ∫ z, g (x, z) := by
    rw [compactRelativeSmoothing4_even_zeroMass L ht hf hEven hMass, norm_mul,
      show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by simp]
    change w x * ((1 / 2 : ℝ) * ‖∫ z : Z, d x z * f z‖) ≤ (1 / 2 : ℝ) * ∫ z, g (x, z)
    have h := norm_integral_le_integral_norm (μ := (volume : Measure Z)) (fun z ↦ d x z * f z)
    simp only [norm_mul] at h
    rw [show (∫ z, g (x, z)) = w x * ∫ z, ‖d x z‖ * ‖f z‖ by
      exact integral_const_mul (μ := (volume : Measure Z)) (w x) (fun z : Z ↦ ‖d x z‖ * ‖f z‖)]
    rw [mul_left_comm (w x)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (hw₀ x)) (by norm_num)
  have hAEM : AEStronglyMeasurable (fun x ↦ w x * ‖compactRelativeSmoothing4 L t f x‖) volume := by
    change AEStronglyMeasurable (fun x : Z ↦ w x * ‖∫ z, q (x - z) * f z‖) volume
    exact hw.aestronglyMeasurable.mul (((hq.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable.mul
      hfa).integral_prod_right').norm
  have hIntegrated := hI.integral_prod_left.const_mul (1 / 2 : ℝ)
  have hSmall : Integrable (fun x ↦ w x * ‖compactRelativeSmoothing4 L t f x‖) :=
    hIntegrated.mono' hAEM (.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (hw₀ x) (norm_nonneg _))]; exact hS x)
  calc
    _ ≤ ∫ x, (1 / 2 : ℝ) * ∫ z, g (x, z) := integral_mono hSmall hIntegrated hS
    _ = (1 / 2 : ℝ) * ∫ z, (∫ x, w x * ‖d x z‖) * ‖f z‖ := by
      rw [integral_const_mul, integral_integral_swap hI]
      simp only [g, ← mul_assoc, integral_mul_const]
      rfl
    _ ≤ _ := by
      have h := integral_mono (by
        simpa only [g, ← mul_assoc, integral_mul_const] using hI.integral_prod_right)
        (hW.const_mul C) fun z ↦
          (mul_le_mul_of_nonneg_right (hDiff z) (norm_nonneg (f z))).trans_eq (mul_assoc _ _ _)
      rw [integral_const_mul] at h
      exact (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq (by ring)

end PAM4D
