import PAM4D.TaggedThirdAllPlacements

/-!
# Actual relative heat transport for anchored signed profiles
-/

open Filter Function MeasureTheory

noncomputable section

namespace PAM4D

variable {L : ℝ} [Fact (0 < L)]

/-- Heat smoothing of an anchored complex density against its own
reference measure, including singular identification measures. -/
def compactRelativeMeasureSmoothing4 {n : ℕ} (L t : ℝ) [Fact (0 < L)]
    (μ : Measure (Fin n → PAMTorus L)) (f : (Fin n → PAMTorus L) → ℂ) (z : Fin n → PAMTorus L) : ℂ :=
  ∫ p, (compactDiagonalProfile4 L t (z - p) : ℂ) * f p ∂μ

theorem compactRelativeMeasureSmoothing4_measurable {n : ℕ} (t : ℝ)
    (μ : Measure (Fin n → PAMTorus L)) [SFinite μ] {f : (Fin n → PAMTorus L) → ℂ} (hf : Measurable f) :
    Measurable (compactRelativeMeasureSmoothing4 L t μ f) := by
  let Z := Fin n → PAMTorus L
  let g (p : Z × Z) := (compactDiagonalProfile4 L t (p.1 - p.2) : ℂ) * f p.2
  have hg : Measurable g := (((Complex.continuous_ofReal.measurable.comp
    (compactDiagonalProfile4_measurable L t)).comp (measurable_fst.sub measurable_snd)).mul
    (hf.comp measurable_snd))
  exact (hg.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable

theorem compactRelativeMeasureSmoothing4_bounded {n : ℕ} {t : ℝ} (ht : 0 < t)
    (μ : Measure (Fin n → PAMTorus L)) {f : (Fin n → PAMTorus L) → ℂ} (hf : Integrable f μ) :
    ∃ B : ℝ, ∀ z, ‖compactRelativeMeasureSmoothing4 L t μ f z‖ ≤ B := by
  obtain ⟨B,hB⟩ := compactDiagonalProfile4_bounded (n := n) L ht
  refine ⟨B * (∫ p, ‖f p‖ ∂μ), fun z => ?_⟩
  unfold compactRelativeMeasureSmoothing4
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (hf.norm.const_mul _) (.of_forall fun p => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)

/-- When a raw profile is carried from one heat radius to another, the
actual relative smoothing operators compose without regularizing or
changing its reference measure. -/
theorem compactRelativeMeasureSmoothing4_transport {n : ℕ} {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (μ : Measure (Fin n → PAMTorus L)) [SFinite μ] {f : (Fin n → PAMTorus L) → ℂ} (hf : Integrable f μ)
    (x : Fin n → PAMTorus L) :
    compactRelativeSmoothing4 L s (compactRelativeMeasureSmoothing4 L t μ f) x =
      compactRelativeMeasureSmoothing4 L (s + t) μ f x := by
  let Z := Fin n → PAMTorus L
  let q (s : ℝ) (z : Z) : ℂ := compactDiagonalProfile4 L s z
  let g (z : Z × Z) := q s (x - z.1) * (q t (z.1 - z.2) * f z.2)
  have hq (s : ℝ) : Measurable (q s) := Complex.continuous_ofReal.measurable.comp
    (compactDiagonalProfile4_measurable L s)
  obtain ⟨Bs,hBs⟩ := compactDiagonalProfile4_bounded (n := n) L hs
  obtain ⟨Bt,hBt⟩ := compactDiagonalProfile4_bounded (n := n) L ht
  have hBs₀ : 0 ≤ Bs := (norm_nonneg _).trans (hBs 0)
  have hBt₀ : 0 ≤ Bt := (norm_nonneg _).trans (hBt 0)
  have hF : Integrable (fun z : Z × Z => f z.2) ((volume : Measure Z).prod μ) := by
    simpa only [one_mul] using (integrable_const (1 : ℂ)).mul_prod hf
  have hg : Integrable g ((volume : Measure Z).prod μ) := by
    refine (hF.norm.const_mul (Bs * Bt)).mono'
      (((hq s).comp (measurable_const.sub measurable_fst)).aestronglyMeasurable.mul
        (((hq t).comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable.mul hF.aestronglyMeasurable))
      (.of_forall fun z => ?_)
    simp only [g, norm_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (hBs _) (hBt _) (norm_nonneg _) hBs₀) (norm_nonneg _)
  change (∫ z, q s (x - z) * (∫ p, q t (z - p) * f p ∂μ)) = ∫ p, q (s + t) (x - p) * f p ∂μ
  simp_rw [← integral_const_mul]
  change (∫ z, ∫ p, g (z,p) ∂μ) = _
  rw [integral_integral_swap hg]
  apply integral_congr_ae
  refine .of_forall fun p => ?_
  have hShift : MeasurePreserving (MeasurableEquiv.addLeft p) (volume : Measure Z) volume :=
    volume_preserving_pi fun j => measurePreserving_add_left volume (p j)
  have h := hShift.integral_comp' (fun z => g (z,p))
  change (∫ z, g (p + z,p)) = ∫ z, g (z,p) at h
  change (∫ z, g (z,p)) = _
  rw [← h]
  dsimp only [g]
  simp_rw [show ∀ z : Z, p + z - p = z from fun z => by abel,
    show ∀ z : Z, x - (p + z) = (x - p) - z from fun z => by abel, ← mul_assoc, integral_mul_const]
  rw [compactDiagonalProfile4_semigroup L hs ht]

/-- At arity three, the physical heat convolution of a raw profile at
radius (R) satisfies the exact weighted arity-kernel estimate from its
norm at radius (R e^{-v}). The reference measure remains arbitrary. -/
theorem taggedThirdSmoothedMeasure_transport_bound (P : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L R v : ℝ} [Fact (0 < L)], 0 < R → 0 < v →
      ∀ (μ : Measure (Fin 5 → PAMTorus L)) [SFinite μ] {f : (Fin 5 → PAMTorus L) → ℂ},
        Measurable f → Integrable f μ →
        let r := R * Real.exp (-v)
        (R ^ 2)⁻¹ * (∫ z, uvScaledExteriorWeight R P z *
          ‖compactRelativeMeasureSmoothing4 L (δ * R ^ 2) μ f z‖) ≤
          C * arityKernel P 3 v * ((r ^ 2)⁻¹ * (∫ z, uvScaledExteriorWeight r P z *
            ‖compactRelativeMeasureSmoothing4 L (δ * r ^ 2) μ f z‖)) := by
  obtain ⟨C,hC,hKernel⟩ := compactRelativeSmoothing4_arityKernel_bound P hδ
  refine ⟨C,hC,?_⟩
  intro L R v hL hR hv μ hμ f hf hfI r
  let s := δ * (R ^ 2 - r ^ 2)
  let t := δ * r ^ 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hrR : r < R := (mul_lt_mul_of_pos_left (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hv)) hR).trans_eq (mul_one R)
  have hs : 0 < s := mul_pos hδ (sub_pos.mpr (pow_lt_pow_left₀ hrR hr.le (by norm_num)))
  have ht : 0 < t := by dsimp [t]; positivity
  let g := compactRelativeMeasureSmoothing4 L t μ f
  have hMg : Measurable g := compactRelativeMeasureSmoothing4_measurable t μ hf
  obtain ⟨B,hB⟩ := compactRelativeMeasureSmoothing4_bounded ht μ hfI
  have h := hKernel (k := 3) (by decide) (L := L) hR hv g hMg hB
  have he (z : Fin 5 → PAMTorus L) : compactRelativeSmoothing4 L s g z =
      compactRelativeMeasureSmoothing4 L (δ * R ^ 2) μ f z := by
    rw [compactRelativeMeasureSmoothing4_transport hs ht μ hfI z]
    congr 1
    dsimp [s,t]
    ring
  let J := ∫ z, uvScaledExteriorWeight R P z * ‖compactRelativeMeasureSmoothing4 L (δ * R ^ 2) μ f z‖
  let I := ∫ z, uvScaledExteriorWeight r P z * ‖g z‖
  have h' : (r / R) ^ 2 * J ≤ C * arityKernel P 3 v * I := by
    change (r / R) ^ 2 * (∫ z : Fin 5 → PAMTorus L, uvScaledExteriorWeight R P z *
      ‖compactRelativeSmoothing4 L s g z‖) ≤ _ at h
    simpa only [he, J, I] using h
  calc
    (R ^ 2)⁻¹ * J = (r ^ 2)⁻¹ * ((r / R) ^ 2 * J) := by field_simp [hR.ne', hr.ne']
    _ ≤ (r ^ 2)⁻¹ * (C * arityKernel P 3 v * I) := mul_le_mul_of_nonneg_left h' (by positivity)
    _ = _ := by change _ = C * arityKernel P 3 v * ((r ^ 2)⁻¹ * I); ring

end PAM4D
