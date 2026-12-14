import PAM4D.Localization
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Uniform mixed discrete–continuous Schur bound for localization of
spatial Fourier modes on a growing torus. The Fourier modes here are
normalized in physical Haar measure. -/

open MeasureTheory
open scoped BigOperators ENNReal

noncomputable section

namespace PAM4D

def periodLiftDecay {n : ℕ} (d : ℕ) (u : Coordinates n) : ℝ := (bracketSq u)⁻¹ ^ d

private theorem periodLiftBracket_pos {n : ℕ} (u : Coordinates n) : 0 < bracketSq u := by
  unfold bracketSq
  positivity

theorem periodLiftDecay_nonneg {n d : ℕ} (u : Coordinates n) : 0 ≤ periodLiftDecay d u :=
  pow_nonneg (inv_nonneg.mpr (periodLiftBracket_pos u).le) _

theorem periodLiftDecay_measurable (n d : ℕ) :
    Measurable (periodLiftDecay (n := n) d) := by
  unfold periodLiftDecay bracketSq
  fun_prop

private theorem periodLiftDecay_lintegral_lt_top {n d : ℕ} (hs : (n : ℝ) < 2 * d) :
    (∫⁻ u : Coordinates n, ENNReal.ofReal (periodLiftDecay d u)) < ∞ := by
  let r : ℝ := 2 * d
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hdim : (Module.finrank ℝ (Coordinates n) : ℝ) < r := by
    simpa [r, Coordinates, Module.finrank_pi] using hs
  have hI : Integrable (fun u : Coordinates n => (1 + ‖u‖ ^ 2) ^ (-r / 2)) :=
    integrable_rpow_neg_one_add_norm_sq hdim
  refine (lintegral_mono fun u => ?_).trans_lt
    (hasFiniteIntegral_iff_enorm.mp hI.hasFiniteIntegral)
  have hu : ‖u‖ ≤ Real.sqrt (∑ j : Fin n, u j ^ 2) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro j
    change |u j| ≤ Real.sqrt _
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun i _ => sq_nonneg (u i)) (Finset.mem_univ j))
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hu 2
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsq
  have hBase : 1 + ‖u‖ ^ 2 ≤ bracketSq u := by unfold bracketSq; linarith
  have hdecay : periodLiftDecay d u = bracketSq u ^ (-r / 2) := by
    unfold periodLiftDecay r
    rw [show -(2 * (d : ℝ)) / 2 = -(d : ℝ) by ring, Real.rpow_neg (periodLiftBracket_pos u).le,
      Real.rpow_natCast, inv_pow]
  rw [hdecay]
  exact (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos
    (by positivity) hBase (by linarith))).trans (Real.ofReal_le_enorm _)

/-- The squared Sobolev weight is integrable above half the spatial dimension. -/
theorem periodLiftDecay_integrable {n d : ℕ} (hs : (n : ℝ) < 2 * d) :
    Integrable (periodLiftDecay (n := n) d) := by
  refine ⟨(periodLiftDecay_measurable n d).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  simpa only [Real.enorm_of_nonneg (periodLiftDecay_nonneg _)] using
    (periodLiftDecay_lintegral_lt_top hs)

private theorem periodLiftDecay_lintegral_translate (n d : ℕ) (p : Coordinates n) :
    (∫⁻ u : Coordinates n, ENNReal.ofReal (periodLiftDecay d (p - u))) =
      ∫⁻ u : Coordinates n, ENNReal.ofReal (periodLiftDecay d u) := by
  have he (u : Coordinates n) : periodLiftDecay d (p - u) = periodLiftDecay d (u - p) := by
    unfold periodLiftDecay bracketSq
    simp only [Pi.sub_apply]
    congr 3
    exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [he, sub_eq_add_neg]
  exact lintegral_add_right_eq_self (fun u => ENNReal.ofReal (periodLiftDecay d u)) (-p)

private theorem sum_norm_sq_le_of_kernel_bound {ι : Type*} (s : Finset ι)
    {A : ℝ} (D : ι → ℝ) (hD : ∀ i, 0 ≤ D i)
    (K a : ι → ℂ) (hK : ∀ i, ‖K i‖ ≤ A * D i) :
    ‖∑ i ∈ s, K i * a i‖ ^ 2 ≤
      A ^ 2 * (∑ i ∈ s, D i) * (∑ i ∈ s, D i * ‖a i‖ ^ 2) := by
  have hb : ‖∑ i ∈ s, K i * a i‖ ≤ A * ∑ i ∈ s, D i * ‖a i‖ := calc
    _ ≤ ∑ i ∈ s, ‖K i * a i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ s, A * (D i * ‖a i‖) := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hK i) (norm_nonneg _)
    _ = _ := (Finset.mul_sum _ _ _).symm
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul s
    (r := fun i => D i * ‖a i‖) (f := D) (g := fun i => D i * ‖a i‖ ^ 2)
    (fun i _ => hD i) (fun i _ => mul_nonneg (hD i) (sq_nonneg _))
    (fun i _ => by ring)
  rw [mul_assoc]
  exact (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans
    (by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hcs (sq_nonneg A))

/-- Localizing its normalized modes by any Fourier convolution kernel
with the indicated off-diagonal decay is uniformly bounded from the
finite-mode ℓ² norm to Euclidean L². The normalization is L⁻⁴ in
dimension eight, as for the two endpoints of a four-dimensional torus kernel. -/
theorem periodLiftSchur_finset {n d : ℕ} (hs : (n : ℝ) < 2 * d) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ (L : ℝ), 1 ≤ L →
      ∀ (K : Coordinates n → Grid n → ℂ) (A : ℝ), 0 ≤ A →
      (∀ u k, ‖K u k‖ ≤ A * periodLiftDecay d (gridPoint (2 * Real.pi / L) k - u)) →
      ∀ (s : Finset (Grid n)) (a : Grid n → ℂ),
        (∫⁻ u : Coordinates n, ENNReal.ofReal
          (‖(Real.sqrt (L⁻¹ ^ n) : ℂ) * ∑ k ∈ s, K u k * a k‖ ^ 2)) ≤
          C * ENNReal.ofReal (A ^ 2) * ∑ k ∈ s, ENNReal.ofReal (‖a k‖ ^ 2) := by
  obtain ⟨B,hB,hRow⟩ := normalized_period_inverseBracketPow hs
  let J := ∫⁻ u : Coordinates n, ENNReal.ofReal (periodLiftDecay d u)
  have hJ : J < ∞ := periodLiftDecay_lintegral_lt_top hs
  refine ⟨B*J, ENNReal.mul_lt_top hB hJ, ?_⟩
  intro L hL K A _hA hK s a
  let D (u : Coordinates n) (k : Grid n) := periodLiftDecay d (gridPoint (2 * Real.pi / L) k - u)
  have hD (u : Coordinates n) (k : Grid n) : 0 ≤ D u k := periodLiftDecay_nonneg _
  have hScale : 0 ≤ L⁻¹ ^ n := pow_nonneg (inv_nonneg.mpr (by linarith)) _
  have hRows (u : Coordinates n) :
      ENNReal.ofReal (L⁻¹ ^ n) * ∑ k ∈ s, ENNReal.ofReal (D u k) ≤ B :=
    (mul_le_mul_left' (ENNReal.sum_le_tsum s) _).trans (hRow L hL u)
  let M (u : Coordinates n) (k : Grid n) := ENNReal.ofReal (D u k) * ENNReal.ofReal (‖a k‖ ^ 2)
  have hM (k : Grid n) : Measurable (fun u => M u k) :=
    ((periodLiftDecay_measurable n d).comp (measurable_const.sub measurable_id)).ennreal_ofReal.mul_const _
  have hpoint (u : Coordinates n) : ENNReal.ofReal
      (‖(Real.sqrt (L⁻¹ ^ n) : ℂ) * ∑ k ∈ s, K u k * a k‖ ^ 2) ≤
        (B * ENNReal.ofReal (A^2)) * ∑ k ∈ s, M u k := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, Real.sq_sqrt hScale, ENNReal.ofReal_mul hScale]
    refine (mul_le_mul_left' (ENNReal.ofReal_le_ofReal
      (sum_norm_sq_le_of_kernel_bound s (D u) (hD u) (K u) a (hK u))) _).trans ?_
    rw [ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => hD _ _)),
      ENNReal.ofReal_mul (sq_nonneg _),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => hD _ _),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg (hD _ _) (sq_nonneg _))]
    simp_rw [ENNReal.ofReal_mul (hD u _)]
    change ENNReal.ofReal (L⁻¹ ^ n) * ((ENNReal.ofReal (A ^ 2) *
      ∑ k ∈ s, ENNReal.ofReal (D u k)) * ∑ k ∈ s, M u k) ≤ _
    calc
      _ = (ENNReal.ofReal (L⁻¹ ^ n) * ∑ k ∈ s, ENNReal.ofReal (D u k)) *
          ENNReal.ofReal (A ^ 2) * ∑ k ∈ s, M u k := by
        simp only [mul_assoc, mul_comm, mul_left_comm]
      _ ≤ _ := mul_le_mul_right' (mul_le_mul_right' (hRows u) _) _
  refine (lintegral_mono hpoint).trans_eq ?_
  rw [lintegral_const_mul _ (Finset.measurable_sum _ fun k _ => hM k), lintegral_finset_sum s]
  · have hcol (k : Grid n) : (∫⁻ u : Coordinates n, M u k) =
        J * ENNReal.ofReal (‖a k‖ ^ 2) := by
      unfold M D
      have hF : Measurable (fun u : Coordinates n =>
          ENNReal.ofReal (periodLiftDecay d (gridPoint (2 * Real.pi / L) k - u))) :=
        ((periodLiftDecay_measurable n d).comp
          (measurable_const.sub measurable_id)).ennreal_ofReal
      rw [lintegral_mul_const _ hF, periodLiftDecay_lintegral_translate]
    simp_rw [hcol, ← Finset.mul_sum]
    ac_rfl
  · exact fun k _ => hM k

private theorem periodLiftDecay_le_one {n d : ℕ} (u : Coordinates n) : periodLiftDecay d u ≤ 1 := by
  have hu : 1 ≤ bracketSq u := by
    unfold bracketSq
    linarith [Finset.sum_nonneg fun j (_ : j ∈ (Finset.univ : Finset (Fin n))) => sq_nonneg (u j)]
  exact pow_le_one₀ (inv_nonneg.mpr (periodLiftBracket_pos u).le) (inv_le_one_of_one_le₀ hu)

/-- The Schur inequality extends to all ℓ² coefficients using absolute
convergence in each Euclidean frequency and Tonelli in the column integral. -/
theorem periodLiftSchur_tsum {n d : ℕ} (hs : (n : ℝ) < 2 * d) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ (L : ℝ), 1 ≤ L →
      ∀ (K : Coordinates n → Grid n → ℂ) (A : ℝ), 0 ≤ A →
      (∀ u k, ‖K u k‖ ≤ A * periodLiftDecay d (gridPoint (2 * Real.pi / L) k - u)) →
      ∀ (a : Grid n → ℂ), Summable (fun k => ‖a k‖ ^ 2) →
        (∀ u, Summable (fun k => ‖K u k * a k‖)) ∧
        (∫⁻ u : Coordinates n, ENNReal.ofReal
          (‖(Real.sqrt (L⁻¹ ^ n) : ℂ) * ∑' k, K u k * a k‖ ^ 2)) ≤
          C * ENNReal.ofReal (A ^ 2) * ∑' k, ENNReal.ofReal (‖a k‖ ^ 2) := by
  obtain ⟨B,hB,hRow⟩ := normalized_period_inverseBracketPow hs
  let J := ∫⁻ u : Coordinates n, ENNReal.ofReal (periodLiftDecay d u)
  have hJ : J < ∞ := periodLiftDecay_lintegral_lt_top hs
  refine ⟨B*J, ENNReal.mul_lt_top hB hJ, ?_⟩
  intro L hL K A hA hK a ha
  let D (u : Coordinates n) (k : Grid n) := periodLiftDecay d (gridPoint (2 * Real.pi / L) k - u)
  have hD (u : Coordinates n) (k : Grid n) : 0 ≤ D u k := periodLiftDecay_nonneg _
  have hScale : 0 < L⁻¹ ^ n := pow_pos (inv_pos.mpr (by linarith)) _
  have hRows (u : Coordinates n) : ENNReal.ofReal (L⁻¹ ^ n) * ∑' k, ENNReal.ofReal (D u k) ≤ B :=
    hRow L hL u
  have hDS (u : Coordinates n) : Summable (D u) := by
    have hf := ENNReal.lt_top_of_mul_ne_top_right ((hRows u).trans_lt hB).ne
      (ENNReal.ofReal_pos.mpr hScale).ne'
    simpa only [ENNReal.toReal_ofReal (hD u _)] using ENNReal.summable_toReal hf.ne
  let R := Real.sqrt (∑' k, ‖a k‖ ^ 2)
  have hR (k : Grid n) : ‖a k‖ ≤ R :=
    Real.le_sqrt_of_sq_le (ha.le_tsum k (fun j _ => sq_nonneg ‖a j‖))
  have hSum (u : Coordinates n) : Summable (fun k => ‖K u k * a k‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
      (((hDS u).mul_left A).mul_right R)
    rw [norm_mul]
    exact mul_le_mul (hK u k) (hR k) (norm_nonneg _) (mul_nonneg hA (hD u k))
  refine ⟨hSum, ?_⟩
  let M (u : Coordinates n) (k : Grid n) := ENNReal.ofReal (D u k) * ENNReal.ofReal (‖a k‖ ^ 2)
  have hM (k : Grid n) : Measurable (fun u => M u k) :=
    ((periodLiftDecay_measurable n d).comp (measurable_const.sub measurable_id)).ennreal_ofReal.mul_const _
  have hpoint (u : Coordinates n) : ENNReal.ofReal
      (‖(Real.sqrt (L⁻¹ ^ n) : ℂ) * ∑' k, K u k * a k‖ ^ 2) ≤
        (B * ENNReal.ofReal (A^2)) * ∑' k, M u k := by
    have hDa : Summable (fun k => D u k * ‖a k‖ ^ 2) :=
      Summable.of_nonneg_of_le (fun k => mul_nonneg (hD u k) (sq_nonneg _))
        (fun k => mul_le_of_le_one_left (sq_nonneg _) (periodLiftDecay_le_one _)) ha
    have hbound : ‖∑' k, K u k * a k‖ ^ 2 ≤
        A ^ 2 * (∑' k, D u k) * (∑' k, D u k * ‖a k‖ ^ 2) :=
      le_of_tendsto_of_tendsto' ((hSum u).of_norm.hasSum.norm.pow 2)
        ((tendsto_const_nhds.mul (hDS u).hasSum).mul hDa.hasSum)
        (fun s => sum_norm_sq_le_of_kernel_bound s (D u) (hD u) (K u) a (hK u))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, Real.sq_sqrt hScale.le, ENNReal.ofReal_mul hScale.le]
    refine (mul_le_mul_left' (ENNReal.ofReal_le_ofReal hbound) _).trans ?_
    rw [ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (tsum_nonneg (hD u))),
      ENNReal.ofReal_mul (sq_nonneg _),
      ENNReal.ofReal_tsum_of_nonneg (hD u) (hDS u),
      ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (hD u k) (sq_nonneg _)) hDa]
    simp_rw [ENNReal.ofReal_mul (hD u _)]
    change ENNReal.ofReal (L⁻¹ ^ n) * ((ENNReal.ofReal (A ^ 2) *
      ∑' k, ENNReal.ofReal (D u k)) * ∑' k, M u k) ≤ _
    calc
      _ = (ENNReal.ofReal (L⁻¹ ^ n) * ∑' k, ENNReal.ofReal (D u k)) *
          ENNReal.ofReal (A ^ 2) * ∑' k, M u k := by
        simp only [mul_assoc, mul_comm, mul_left_comm]
      _ ≤ _ := mul_le_mul_right' (mul_le_mul_right' (hRows u) _) _
  have hcol (k : Grid n) : (∫⁻ u : Coordinates n, M u k) =
      J * ENNReal.ofReal (‖a k‖ ^ 2) := by
    unfold M D
    have hF : Measurable (fun u : Coordinates n =>
        ENNReal.ofReal (periodLiftDecay d (gridPoint (2 * Real.pi / L) k - u))) :=
      ((periodLiftDecay_measurable n d).comp
        (measurable_const.sub measurable_id)).ennreal_ofReal
    rw [lintegral_mul_const _ hF, periodLiftDecay_lintegral_translate]
  refine (lintegral_mono hpoint).trans_eq ?_
  rw [lintegral_const_mul _ (Measurable.ennreal_tsum hM), lintegral_tsum (fun k => (hM k).aemeasurable)]
  simp_rw [hcol, ENNReal.tsum_mul_left]
  ac_rfl

end PAM4D
