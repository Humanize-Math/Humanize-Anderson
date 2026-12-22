import Critical.MaskSymbolDiff
import FixedMass.ScreeningPeriodicGrid

/-!
# Decay of the anisotropic Fourier series

The mode identities and summation by parts below follow the private
helpers of FixedMass.ScreeningCorrectionKernelDecay. The estimates use
the translated slices and include the full interval of radii up to one.
-/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace Critical.Shield.Symbol
open FixedMass Modes

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 600000

theorem unitKernelMode_norm (k : Grid 4) (x : UnitTorus) : ‖torusOperatorModeFn 1 k x‖ = 1 := by
  simp [torusOperatorModeFn, norm_prod, Circle.norm_coe]

private theorem unitKernelMode_add (k l : Grid 4) (x : UnitTorus) :
    torusOperatorModeFn 1 (k + l) x = torusOperatorModeFn 1 k x * torusOperatorModeFn 1 l x := by
  simp only [torusOperatorModeFn, inv_one, one_pow, Complex.ofReal_one, one_mul, Pi.add_apply,
    fourier_add, Finset.prod_mul_distrib]

def unitKernelSeries (a : Grid 4 → ℂ) (x : UnitTorus) : ℂ :=
  ∑' k, a k * torusOperatorModeFn 1 k x

private theorem unitKernelSeries_norm_le {a : Grid 4 → ℂ} (ha : Summable (fun k => ‖a k‖))
    (x : UnitTorus) : ‖unitKernelSeries a x‖ ≤ ∑' k, ‖a k‖ := by
  unfold unitKernelSeries
  have h : (fun k : Grid 4 => ‖a k * torusOperatorModeFn 1 k x‖) = fun k => ‖a k‖ := by
    funext k
    rw [norm_mul, unitKernelMode_norm, mul_one]
  exact (norm_tsum_le_tsum_norm (h.symm ▸ ha)).trans_eq (congrArg tsum h)

private theorem unitKernelSeries_difference {a : Grid 4 → ℂ} (ha : Summable (fun k => ‖a k‖))
    (i : Fin 4) (x : UnitTorus) :
    unitKernelSeries (fun k => a (k + Pi.single i (1 : ℤ)) - a k) x =
      (torusOperatorModeFn 1 (- (Pi.single i (1 : ℤ) : Grid 4)) x - 1) * unitKernelSeries a x := by
  let e : Grid 4 := Pi.single i (1 : ℤ)
  have hS : Summable (fun k => a k * torusOperatorModeFn 1 k x) := by
    apply Summable.of_norm
    simpa only [norm_mul, unitKernelMode_norm, mul_one] using ha
  have hT : Summable (fun k => a (k + e) * torusOperatorModeFn 1 k x) := by
    apply Summable.of_norm
    simp only [norm_mul, unitKernelMode_norm, mul_one]
    exact ha.comp_injective (fun _ _ h => add_right_cancel h)
  unfold unitKernelSeries
  change (∑' k, (a (k + e) - a k) * torusOperatorModeFn 1 k x) = _
  simp only [sub_mul, hT.tsum_sub hS, one_mul]
  congr 1
  have hEq (k : Grid 4) : a (k + e) * torusOperatorModeFn 1 k x =
      (a (k + e) * torusOperatorModeFn 1 (k + e) x) * torusOperatorModeFn 1 (-e) x := by
    rw [mul_assoc, ← unitKernelMode_add, add_neg_cancel_right]
  simp_rw [hEq, tsum_mul_right]
  rw [show (∑' k : Grid 4, a (k + e) * torusOperatorModeFn 1 (k + e) x) =
      ∑' k, a k * torusOperatorModeFn 1 k x from
        (Equiv.addRight e).tsum_eq (fun k : Grid 4 => a k * torusOperatorModeFn 1 k x)]
  ring

private theorem unitKernelSeries_gridDifference {n : ℕ} (a : Grid 4 → ℂ) (i : Fin 4)
    (ha : ∀ t < n, Summable (fun k => ‖correctionGridDifference i a t k‖)) (x : UnitTorus) :
    unitKernelSeries (correctionGridDifference i a n) x =
      (torusOperatorModeFn 1 (- (Pi.single i (1 : ℤ) : Grid 4)) x - 1) ^ n * unitKernelSeries a x := by
  induction n with
  | zero => simp [correctionGridDifference]
  | succ n ih =>
    change unitKernelSeries (fun k => correctionGridDifference i a n (k + Pi.single i (1 : ℤ)) -
        correctionGridDifference i a n k) x = _
    rw [unitKernelSeries_difference (ha n (Nat.lt_succ_self _)),
      ih (fun t ht => ha t (Nat.lt_succ_of_lt ht)), pow_succ]
    ring

private theorem unitKernelMode_single (i : Fin 4) (x : UnitTorus) :
    torusOperatorModeFn 1 (Pi.single i (1 : ℤ)) x = fourier (1 : ℤ) (x i) := by
  simp only [torusOperatorModeFn, inv_one, one_pow, Complex.ofReal_one, one_mul]
  rw [Finset.prod_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

private theorem unitKernelMode_neg (k : Grid 4) (x : UnitTorus) :
    torusOperatorModeFn 1 (-k) x = conj (torusOperatorModeFn 1 k x) := by
  simp only [torusOperatorModeFn, inv_one, one_pow, Complex.ofReal_one, one_mul, Pi.neg_apply, fourier_neg, map_prod]

private theorem dist_coord_le_unitKernelMode_sub_one (i : Fin 4) (x : UnitTorus) :
    dist (x i) 0 ≤ ‖torusOperatorModeFn 1 (- (Pi.single i (1 : ℤ) : Grid 4)) x - 1‖ := by
  rw [unitKernelMode_neg, ← map_one (starRingEnd ℂ), ← map_sub, Complex.norm_conj, unitKernelMode_single]
  let z : ℂ := fourier (1 : ℤ) (x i)
  let d := dist (x i) (0 : AddCircle (1 : ℝ))
  have hd₀ : 0 ≤ d := dist_nonneg
  have hd : d ≤ 1 / 2 := by
    dsimp only [d]
    rw [dist_zero_right]
    simpa only [abs_one] using AddCircle.norm_le_half_period (1 : ℝ) (x := x i) one_ne_zero
  have hLower : 2 * d ≤ Real.sin (Real.pi * d) := by
    have h := Real.mul_le_sin (mul_nonneg Real.pi_pos.le hd₀) (by linarith only [mul_le_mul_of_nonneg_left hd Real.pi_pos.le])
    convert h using 1
    field_simp [Real.pi_ne_zero]
    ring
  have hGauge := unitCutoffGauge_eq_sin_dist (0 : UnitTorus) x (1 : ℝ) i
  change ((1 - (fourier 1 (x i - (0 : AddCircle (1 : ℝ)))).re) / 2) / (1 : ℝ) ^ 2 =
    Real.sin (Real.pi * d) ^ 2 / (1 : ℝ) ^ 2 at hGauge
  rw [sub_zero] at hGauge
  change ((1 - z.re) / 2) / (1 : ℝ) ^ 2 = Real.sin (Real.pi * d) ^ 2 / (1 : ℝ) ^ 2 at hGauge
  have hZ : Complex.normSq z = 1 := by
    rw [← Complex.sq_norm, show ‖z‖ = 1 from Circle.norm_coe _, one_pow]
  have hDsq : ‖z - 1‖ ^ 2 = 4 * Real.sin (Real.pi * d) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero]
    rw [Complex.normSq_apply] at hZ
    norm_num at hGauge
    nlinarith only [hGauge,hZ]
  have hLower₂ := pow_le_pow_left₀ (mul_nonneg (by norm_num) hd₀) hLower 2
  apply (sq_le_sq₀ hd₀ (norm_nonneg _)).1
  change d ^ 2 ≤ ‖z - 1‖ ^ 2
  rw [hDsq]
  nlinarith only [hLower₂,sq_nonneg d]

theorem power_decay :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {G : KineticMatrix}, matrixCube G (1/8) →
      ∀ {r : ℝ}, 0 < r → r ≤ 1 → ∀ x : UnitTorus,
      ‖unitKernelSeries (coeff G r) x‖ ≤ B/r^6 ∧
      dist x 0 ^ 8 * ‖unitKernelSeries (coeff G r) x‖ ≤ B*r^2 := by
  obtain ⟨B₀,hB₀,hL₀⟩ := coeff_sum
  obtain ⟨B₈,_,hL₈⟩ := diff_sum 8 (by decide)
  let B := max B₀ (max B₈ (B₀*(4*Real.pi)^8))
  refine ⟨B,hB₀.trans (le_max_left _ _),?_⟩
  intro G hG r hr hr₁ x
  let a := coeff G r
  have ⟨hA,hSum₀⟩ := hL₀ hG hr hr₁
  have hs : ‖unitKernelSeries a x‖ ≤ B₀/r^6 := (unitKernelSeries_norm_le hA x).trans hSum₀
  refine ⟨hs.trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)),?_⟩
  by_cases hStep : 4*Real.pi*r ≤ 1
  · obtain ⟨i,hi⟩ := Finite.exists_max (fun i : Fin 4 => dist (x i) (0 : AddCircle (1 : ℝ)))
    have hiDist : dist x 0 = dist (x i) (0 : AddCircle (1 : ℝ)) := by
      apply le_antisymm
      · exact (dist_pi_le_iff (dist_nonneg : 0 ≤ dist (x i) (0 : AddCircle (1 : ℝ)))).2 hi
      · exact (dist_pi_le_iff (dist_nonneg : 0 ≤ dist x (0 : UnitTorus))).1
          (show dist x (0 : UnitTorus) ≤ dist x 0 from le_rfl) i
    have hℓ (n : ℕ) (hn : n < 8) : Summable (fun k => ‖correctionGridDifference i a n k‖) := by
      have h := diff_sum n (by omega)
      obtain ⟨_,_,h⟩ := h
      exact (h hG hr hr₁ (.inr hStep) i).1
    have ⟨hℓ₈,hBound₈⟩ := hL₈ hG hr hr₁ (.inr hStep) i
    have hAbs := (unitKernelSeries_norm_le hℓ₈ x).trans hBound₈
    have hIdentity := unitKernelSeries_gridDifference a i hℓ x
    rw [hIdentity, norm_mul, Complex.norm_pow] at hAbs
    calc
      _ ≤ ‖torusOperatorModeFn 1 (- (Pi.single i (1 : ℤ) : Grid 4)) x - 1‖ ^ 8 * ‖unitKernelSeries a x‖ := by
        rw [hiDist]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ dist_nonneg (dist_coord_le_unitKernelMode_sub_one i x) _) (norm_nonneg _)
      _ ≤ B₈ * r ^ 8 / r ^ 6 := hAbs
      _ = B₈ * r ^ 2 := by field_simp [hr.ne']; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_right _ _)) (sq_nonneg _)
  · have hd : dist x 0 ≤ 1 := by
      apply (dist_pi_le_iff zero_le_one).2
      intro i
      change dist (x i) (0 : AddCircle (1:ℝ)) ≤ _
      rw [dist_zero_right]
      have h := AddCircle.norm_le_half_period (1:ℝ) (x := x i) one_ne_zero
      rw [abs_one] at h
      linarith
    have hu : 1 ≤ (4*Real.pi*r)^8 := one_le_pow₀ (le_of_not_ge hStep)
    calc
      _ ≤ ‖unitKernelSeries a x‖ := mul_le_of_le_one_left (norm_nonneg _)
        (pow_le_one₀ dist_nonneg hd)
      _ ≤ B₀/r^6 := hs
      _ ≤ B₀/r^6 * (4*Real.pi*r)^8 := le_mul_of_one_le_right (by positivity) hu
      _ = B₀*(4*Real.pi)^8*r^2 := by field_simp [hr.ne']; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (le_trans (le_max_right _ _) (le_max_right _ _)) (sq_nonneg _)

end Critical.Shield.Symbol
