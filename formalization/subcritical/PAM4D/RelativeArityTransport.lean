import PAM4D.RelativeHeatMoments
import PAM4D.RelativeTransport

/-!
# Arity-dependent relative heat transport

The cutoff-independent spatial estimate uses the actual logarithmic
diameter moment of the relative heat law.
-/

open Filter MeasureTheory Set
open scoped BigOperators

noncomputable section

namespace PAM4D

variable {n : ℕ} {L : ℝ} [Fact (0 < L)]

private abbrev Z := Fin n → PAMTorus L

/-- Weighted (L^1) convolution bound for the actual relative heat
kernel, with the input norm at the smaller radius. -/
theorem compactRelativeSmoothing4_weighted_young {r R t B : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (ht : 0 < t) (P : ℕ) {f : Z (n := n) (L := L) → ℂ} (hf : Measurable f)
    (hB : ∀ z, ‖f z‖ ≤ B) :
    (∫ x, uvScaledExteriorWeight R P x * ‖compactRelativeSmoothing4 L t f x‖) ≤
      (∫ x : Z (n := n) (L := L), uvScaledExteriorWeight R P x * compactDiagonalProfile4 L t x) *
        ∫ z, uvScaledExteriorWeight r P z * ‖f z‖ := by
  let Z₀ := Z (n := n) (L := L)
  let μ : Measure Z₀ := volume
  let w := uvScaledExteriorWeight (n := n) (L := L) R P
  let w' := uvScaledExteriorWeight (n := n) (L := L) r P
  let q := compactDiagonalProfile4 (n := n) L t
  let F (p : Z₀ × Z₀) := w p.1 * (q (p.1 - p.2) * ‖f p.2‖)
  let g (x : Z₀) := w x * ‖compactRelativeSmoothing4 L t f x‖
  have hR := hr.trans_le hrR
  have hw (x : Z₀) : 0 ≤ w x := zero_le_one.trans (uvScaledExteriorWeight_one_le hR P x)
  have hq₀ (x : Z₀) : 0 ≤ q x := compactDiagonalProfile4_nonneg L t x
  have hqm : Measurable q := compactDiagonalProfile4_measurable L t
  have hwm : Measurable w := (uvScaledExteriorWeight_continuous R P L).measurable
  have hFm : Measurable F := (hwm.comp measurable_fst).mul
    ((hqm.comp (measurable_fst.sub measurable_snd)).mul (hf.norm.comp measurable_snd))
  obtain ⟨A, hA⟩ := (isCompact_range (uvScaledExteriorWeight_continuous (n := n) R P L)).bddAbove
  obtain ⟨Q, hQ⟩ := compactDiagonalProfile4_bounded (n := n) L ht
  have hQ' (x : Z₀) : q x ≤ Q := by
    simpa only [q, Complex.norm_real, Real.norm_of_nonneg (compactDiagonalProfile4_nonneg L t x)] using hQ x
  have hQ₀ : 0 ≤ Q := (hq₀ 0).trans (hQ' 0)
  have hA₀ : 0 ≤ A := (hw 0).trans (hA (mem_range_self 0))
  have hFI : Integrable F (μ.prod μ) := by
    refine memLp_one_iff_integrable.mp (MemLp.of_bound hFm.aestronglyMeasurable (A * (Q * B))
      (.of_forall fun p ↦ ?_))
    rw [Real.norm_of_nonneg (show 0 ≤ F p from mul_nonneg (hw _) (mul_nonneg (hq₀ _) (norm_nonneg _)))]
    exact mul_le_mul (hA (mem_range_self p.1))
      (mul_le_mul (hQ' _) (hB _) (norm_nonneg _) hQ₀)
      (mul_nonneg (hq₀ _) (norm_nonneg _)) hA₀
  have hDom (x : Z₀) : g x ≤ ∫ z, F (x, z) ∂μ := by
    have h := norm_integral_le_integral_norm (μ := μ) fun z ↦ (q (x - z) : ℂ) * f z
    have he (z : Z₀) : ‖(q (x - z) : ℂ) * f z‖ = q (x - z) * ‖f z‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hq₀ _)]
    simp only [he] at h
    simpa only [g, F, integral_const_mul] using mul_le_mul_of_nonneg_left h (hw x)
  have hgm : Measurable g := by
    have h : Measurable (fun p : Z₀ × Z₀ ↦ (q (p.1 - p.2) : ℂ) * f p.2) :=
      (Complex.continuous_ofReal.measurable.comp (hqm.comp (measurable_fst.sub measurable_snd))).mul
        (hf.comp measurable_snd)
    exact hwm.mul h.stronglyMeasurable.integral_prod_right'.measurable.norm
  have hgi : Integrable g μ := hFI.integral_prod_left.mono' hgm.aestronglyMeasurable
    (.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (show 0 ≤ g x from mul_nonneg (hw _) (norm_nonneg _))]
      exact hDom x)
  have hKernel (z : Z₀) : (∫ x, F (x, z) ∂μ) ≤
      (∫ x, w x * q x ∂μ) * (w' z * ‖f z‖) := by
    have hMP : MeasurePreserving (MeasurableEquiv.addLeft z) μ μ :=
      volume_preserving_pi fun j ↦ measurePreserving_add_left volume (z j)
    have hEq : (∫ x, F (x, z) ∂μ) = ∫ x, w (x + z) * (q x * ‖f z‖) ∂μ := by
      have h := hMP.integral_comp' (fun x ↦ F (x, z))
      change (∫ x, w (z + x) * (q (z + x - z) * ‖f z‖) ∂μ) = ∫ x, F (x, z) ∂μ at h
      simpa only [add_comm z, add_sub_cancel_right] using h.symm
    have hi (y : Z₀) : Integrable (fun x ↦ w (x + y) * (q x * ‖f z‖)) μ := by
      refine memLp_one_iff_integrable.mp (MemLp.of_bound ?_ (A * (Q * B)) (.of_forall fun x ↦ ?_))
      · exact ((hwm.comp (measurable_id.add measurable_const)).mul
          (hqm.mul measurable_const)).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (mul_nonneg (hw _) (mul_nonneg (hq₀ _) (norm_nonneg _)))]
        exact mul_le_mul (hA (mem_range_self (x + y)))
          (mul_le_mul (hQ' _) (hB _) (norm_nonneg _) hQ₀)
          (mul_nonneg (hq₀ _) (norm_nonneg _)) hA₀
    have hi' : Integrable (fun x ↦ w x * q x) μ := by
      refine memLp_one_iff_integrable.mp (MemLp.of_bound (hwm.mul hqm).aestronglyMeasurable
        (A * Q) (.of_forall fun x ↦ ?_))
      rw [Real.norm_of_nonneg (mul_nonneg (hw _) (hq₀ _))]
      exact mul_le_mul (hA (mem_range_self x)) (hQ' _) (hq₀ _) hA₀
    rw [hEq, ← integral_mul_const]
    refine integral_mono (hi z) (hi'.mul_const _) fun x ↦ ?_
    have h := (uvScaledExteriorWeight_add hR P x z).trans (mul_le_mul_of_nonneg_left
      (uvScaledExteriorWeight_scale_le hr hrR P z) (hw x))
    exact (mul_le_mul_of_nonneg_right h (mul_nonneg (hq₀ _) (norm_nonneg _))).trans_eq (by ring)
  have hw'i : Integrable (fun z ↦ w' z * ‖f z‖) μ := by
    obtain ⟨A', hA'⟩ := (isCompact_range (uvScaledExteriorWeight_continuous (n := n) r P L)).bddAbove
    have hw'₀ (z : Z₀) : 0 ≤ w' z := zero_le_one.trans (uvScaledExteriorWeight_one_le hr P z)
    refine memLp_one_iff_integrable.mp (MemLp.of_bound
      ((uvScaledExteriorWeight_continuous r P L).measurable.mul hf.norm).aestronglyMeasurable
      (A' * B) (.of_forall fun z ↦ ?_))
    rw [Real.norm_of_nonneg (mul_nonneg (hw'₀ z) (norm_nonneg _))]
    exact mul_le_mul (hA' (mem_range_self z)) (hB _) (norm_nonneg _)
      ((hw'₀ z).trans (hA' (mem_range_self z)))
  change (∫ x, g x ∂μ) ≤ _
  calc
    _ ≤ (∫ x, ∫ z, F (x, z) ∂μ ∂μ) := integral_mono hgi hFI.integral_prod_left hDom
    _ = ∫ z, ∫ x, F (x, z) ∂μ ∂μ := integral_integral_swap hFI
    _ ≤ (∫ z, (∫ x, w x * q x ∂μ) * (w' z * ‖f z‖) ∂μ) :=
      integral_mono hFI.integral_prod_right (hw'i.const_mul _) hKernel
    _ = _ := integral_const_mul _ _

/-- On the logarithmic clock, the weighted relative heat transport
times the arity scaling has the manuscript's integrable arity kernel.
The numerical prefactor is uniform in the arity and period. -/
theorem compactRelativeSmoothing4_arityKernel_bound (P : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {k : ℕ} (_ : 3 ≤ k) {L R v : ℝ} [Fact (0 < L)],
      0 < R → 0 < v → ∀ {B : ℝ} (f : (Fin (2 * k - 1) → PAMTorus L) → ℂ),
        Measurable f → (∀ z, ‖f z‖ ≤ B) →
        let r := R * Real.exp (-v)
        let t := δ * (R ^ 2 - r ^ 2)
        (r / R) ^ (2 * k - 4) *
          (∫ x, uvScaledExteriorWeight R P x * ‖compactRelativeSmoothing4 L t f x‖) ≤
          C * arityKernel P k v * ∫ z, uvScaledExteriorWeight r P z * ‖f z‖ := by
  obtain ⟨D, hD, hMoment⟩ := compactDiagonalProfile4_diameter_moment_log P
  let C := D * (1 + Real.sqrt δ) ^ P
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro k hk L R v hL hR hv B f hf hB
  let r := R * Real.exp (-v)
  let t := δ * (R ^ 2 - r ^ 2)
  let w := uvScaledExteriorWeight (n := 2 * k - 1) (L := L) R P
  let w' := uvScaledExteriorWeight (n := 2 * k - 1) (L := L) r P
  let g := Real.sqrt ((1 - Real.exp (-2 * v)) * Real.log (2 * (k : ℝ) + 1))
  have hr : 0 < r := by dsimp [r]; positivity
  have hrR : r < R :=
    (mul_lt_mul_of_pos_left (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hv)) hR).trans_eq (mul_one R)
  have ht : 0 < t :=
    mul_pos hδ (sub_pos.mpr (pow_lt_pow_left₀ hrR hr.le (by norm_num)))
  have hCast : ((2 * k - 1 : ℕ) : ℝ) + 2 = 2 * (k : ℝ) + 1 := by
    rw [Nat.cast_sub (show 1 ≤ 2 * k by omega), Nat.cast_mul]
    norm_num
    ring
  have hScale : (r / R) ^ (2 * k - 4) = Real.exp (-(2 * (k : ℝ) - 4) * v) := by
    rw [show r / R = Real.exp (-v) by dsimp [r]; field_simp [hR.ne'],
      ← Real.exp_nat_mul, Nat.cast_sub (show 4 ≤ 2 * k by omega), Nat.cast_mul]
    push_cast
    congr 1
    ring
  have he : Real.exp (-v) ^ 2 = Real.exp (-2 * v) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have htEq : t = δ * R ^ 2 * (1 - Real.exp (-2 * v)) := by
    dsimp [t, r]
    rw [mul_pow, he]
    ring
  have hroot : Real.sqrt (t * Real.log (((2 * k - 1 : ℕ) : ℝ) + 2)) / R = Real.sqrt δ * g := by
    rw [hCast, htEq]
    rw [show δ * R ^ 2 * (1 - Real.exp (-2 * v)) * Real.log (2 * (k : ℝ) + 1) =
      R ^ 2 * (δ * ((1 - Real.exp (-2 * v)) * Real.log (2 * (k : ℝ) + 1))) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hR.le, Real.sqrt_mul hδ.le]
    change (R * (Real.sqrt δ * g)) / R = _
    field_simp [hR.ne']
  have hPow : (1 + Real.sqrt δ * g) ^ P ≤ (1 + Real.sqrt δ) ^ P * (1 + g) ^ P := by
    rw [← mul_pow]
    have hg : 0 ≤ g := Real.sqrt_nonneg _
    apply pow_le_pow_left₀ (by positivity)
    nlinarith only [Real.sqrt_nonneg δ, hg]
  have hQ : (∫ x : Fin (2 * k - 1) → PAMTorus L, w x * compactDiagonalProfile4 L t x) ≤
      C * (1 + g) ^ P := by
    have h := hMoment (n := 2 * k - 1) (L := L) hR ht
    rw [hroot] at h
    exact h.trans ((mul_le_mul_of_nonneg_left hPow hD).trans_eq (by dsimp [C]; ring))
  have hIn : 0 ≤ ∫ z, w' z * ‖f z‖ := integral_nonneg fun z ↦
    mul_nonneg (zero_le_one.trans (uvScaledExteriorWeight_one_le hr P z)) (norm_nonneg _)
  have hY := compactRelativeSmoothing4_weighted_young hr hrR.le ht P hf hB
  have h : (r / R) ^ (2 * k - 4) * (∫ x, w x * ‖compactRelativeSmoothing4 L t f x‖) ≤
      (r / R) ^ (2 * k - 4) * ((C * (1 + g) ^ P) * ∫ z, w' z * ‖f z‖) :=
    mul_le_mul_of_nonneg_left (hY.trans (mul_le_mul_of_nonneg_right hQ hIn)) (by positivity)
  change (r / R) ^ (2 * k - 4) * (∫ x, w x * ‖compactRelativeSmoothing4 L t f x‖) ≤
    C * arityKernel P k v * ∫ z, w' z * ‖f z‖
  refine h.trans_eq ?_
  rw [hScale, arityKernel, Real.rpow_natCast]
  change Real.exp (-(2 * (k : ℝ) - 4) * v) * ((C * (1 + g) ^ P) * ∫ z, w' z * ‖f z‖) =
    C * (Real.exp (-(2 * (k : ℝ) - 4) * v) * (1 + g) ^ P) * ∫ z, w' z * ‖f z‖
  ring

end PAM4D
