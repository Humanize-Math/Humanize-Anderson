import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.CharacteristicFunction

/-!
# Degree blocks and characteristic functions

The inputs are the tested cumulant estimates and the tested approximation
estimates. The probability integrals are taken on the common noise space.
-/

open Filter MeasureTheory Set
open scoped BigOperators Topology

noncomputable section

namespace PAM4D

section Cumulant

variable {V : Type*} [AddCommMonoid V] [Module ℝ V]

/-- Expansion of a normalized multilinear cumulant over the individual slot degrees.
With `h = g²`, the residual factor `|g|^(k-2)` is `h^(k/2-1)`. -/
theorem normalized_cumulant_bound {k K : ℕ} (hk : 2 ≤ k)
    (cumulant : MultilinearMap ℝ (fun _ : Fin k ↦ V) ℝ)
    (slot : Fin k → Fin K → V) {g C : ℝ} (hg : g ≠ 0)
    (hslot : ∀ d : Fin k → Fin K,
      |cumulant (fun i ↦ slot i (d i))| ≤ C * (g ^ 2) ^ (k - 1)) :
    |cumulant (fun i ↦ g⁻¹ • ∑ d, slot i d)| ≤
      ((K : ℝ) ^ k * C) * |g| ^ (k - 2) := by
  have hgabs : |g| ≠ 0 := abs_ne_zero.mpr hg
  have hpow : k + (k - 2) = 2 * (k - 1) := by omega
  have hf : (|g|⁻¹) ^ k * (g ^ 2) ^ (k - 1) = |g| ^ (k - 2) := by
    rw [← sq_abs, ← pow_mul, ← hpow, pow_add, inv_pow, ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ hgabs), one_mul]
  classical
  rw [cumulant.map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    cumulant.map_sum, smul_eq_mul, abs_mul, abs_pow, abs_inv]
  calc
    |g|⁻¹ ^ k * |∑ d : Fin k → Fin K, cumulant (fun i ↦ slot i (d i))| ≤
        |g|⁻¹ ^ k * ∑ d : Fin k → Fin K, |cumulant (fun i ↦ slot i (d i))| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ |g|⁻¹ ^ k * ∑ _d : Fin k → Fin K, (C * (g ^ 2) ^ (k - 1)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun d _ ↦ hslot d) (by positivity)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
      calc
        |g|⁻¹ ^ k * ((K : ℝ) ^ k * (C * (g ^ 2) ^ (k - 1))) =
            ((K : ℝ) ^ k * C) * (|g|⁻¹ ^ k * (g ^ 2) ^ (k - 1)) := by ring
        _ = _ := by rw [hf]

/-- Fixed-block cumulants of orders at least three vanish uniformly in every
parameter for which the same slot estimate holds. -/
theorem normalized_cumulants_vanish {ι P : Type*} {l : Filter ι} {k K : ℕ} (hk : 3 ≤ k)
    {g : ι → ℝ} (hg : Tendsto g l (𝓝 0)) {C : ℝ}
    (cumulant : ι → P → MultilinearMap ℝ (fun _ : Fin k ↦ V) ℝ)
    (slot : ι → P → Fin k → Fin K → V)
    (hslot : ∀ᶠ n in l, g n ≠ 0 ∧ ∀ (p : P) (d : Fin k → Fin K),
      |cumulant n p (fun i ↦ slot n p i (d i))| ≤ C * (g n ^ 2) ^ (k - 1)) :
    ∀ η > 0, ∀ᶠ n in l, ∀ p, |cumulant n p (fun i ↦ (g n)⁻¹ • ∑ d, slot n p i d)| < η := by
  have hp := (hg.abs.pow (k - 2)).const_mul ((K : ℝ) ^ k * C)
  have hne : k - 2 ≠ 0 := by omega
  simp only [abs_zero, zero_pow hne, mul_zero] at hp
  intro η hη
  filter_upwards [hslot, hp.eventually (Iio_mem_nhds hη)] with n hs hn p
  exact (normalized_cumulant_bound (by omega) (cumulant n p) (slot n p) hs.1
    (hs.2 p)).trans_lt hn

end Cumulant

section Moments

/-- Set partitions of the labelled slots in a scalar moment. -/
def slotPartitions (r : ℕ) : Finset (Finset (Finset (Fin r))) := by
  classical
  exact Finset.univ.filter fun blocks ↦
    (∀ B ∈ blocks, (B : Finset (Fin r)).Nonempty) ∧
      (∀ B ∈ blocks, ∀ C ∈ blocks, B ≠ C → Disjoint B C) ∧
      (∀ j : Fin r, ∃ B ∈ blocks, j ∈ B)

/-- A Gaussian moment written as the sum over pair partitions. -/
def gaussianPairMoment (v : ℝ) (r : ℕ) : ℝ := by
  classical
  exact ∑ blocks ∈ (slotPartitions r).filter (fun blocks ↦ ∀ B ∈ blocks, B.card = 2),
    v ^ blocks.card

/-- The ordinary moment–cumulant identity retains exactly the pair partitions
when the first and higher cumulants tend to zero. -/
theorem tendsto_moment_of_cumulants {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {l : Filter ι} {X : ι → Ω → ℝ}
    {cumulant : ι → ℕ → ℝ} {v : ℝ}
    (hfirst : ∀ i, cumulant i 1 = 0)
    (hsecond : Tendsto (fun i ↦ cumulant i 2) l (𝓝 v))
    (hhigher : ∀ k ≥ 3, Tendsto (fun i ↦ cumulant i k) l (𝓝 0))
    (hmoment : ∀ i r, (∫ ω, X i ω ^ r ∂μ) =
      ∑ blocks ∈ slotPartitions r, ∏ B ∈ blocks, cumulant i B.card) (r : ℕ) :
    Tendsto (fun i ↦ ∫ ω, X i ω ^ r ∂μ) l (𝓝 (gaussianPairMoment v r)) := by
  classical
  let c (k : ℕ) := if k = 2 then v else 0
  have hlim (k : ℕ) (hk : 0 < k) : Tendsto (fun i ↦ cumulant i k) l (𝓝 (c k)) := by
    by_cases h1 : k = 1
    · subst k
      simpa only [c, hfirst, if_neg (by decide : (1 : ℕ) ≠ 2)] using
        (tendsto_const_nhds : Tendsto (fun _ : ι ↦ (0 : ℝ)) l (𝓝 0))
    by_cases h2 : k = 2
    · simpa [c, h2] using hsecond
    · simpa [c, h2] using hhigher k (by omega)
  have hs : Tendsto (fun i ↦ ∑ blocks ∈ slotPartitions r, ∏ B ∈ blocks, cumulant i B.card)
      l (𝓝 (∑ blocks ∈ slotPartitions r, ∏ B ∈ blocks, c B.card)) := by
    apply tendsto_finset_sum
    intro blocks hb
    apply tendsto_finset_prod
    intro B hB
    have hne := (Finset.mem_filter.mp (show blocks ∈ slotPartitions r from hb)).2.1 B hB
    exact hlim B.card (Finset.card_pos.mpr hne)
  have hsum : (∑ blocks ∈ slotPartitions r, ∏ B ∈ blocks, c B.card) =
      gaussianPairMoment v r := by
    rw [gaussianPairMoment, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro blocks _
    split_ifs with h
    · rw [← Finset.prod_const]
      exact Finset.prod_congr rfl (fun B hB ↦ by simp [c, h B hB])
    · push_neg at h
      obtain ⟨B, hB, hne⟩ := h
      exact Finset.prod_eq_zero hB (by simp [c, hne])
  rw [hsum] at hs
  simpa only [hmoment] using hs

end Moments

section Phase

theorem unit_phase_lipschitz :
    LipschitzWith 1 (fun x : ℝ ↦ Complex.exp ((x : ℂ) * Complex.I)) := by
  have h (x : ℝ) : HasDerivAt (fun y : ℝ ↦ Complex.exp ((y : ℂ) * Complex.I))
      (Complex.exp ((x : ℂ) * Complex.I) * Complex.I) x := by
    simpa only [one_mul, Complex.ofRealCLM_apply, Complex.ofReal_one] using
      ((Complex.ofRealCLM.hasDerivAt (x := x)).mul_const Complex.I).cexp
  apply lipschitzWith_of_nnnorm_deriv_le (fun x ↦ (h x).differentiableAt)
  intro x
  rw [(h x).deriv]
  apply NNReal.coe_le_coe.mp
  simp [Complex.norm_exp_ofReal_mul_I]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A characteristic function of a scalar observation on the noise space.
For a vector of tests the observation is the scalar linear combination
specified by the characteristic frequency. -/
def testedCharacteristic (μ : Measure Ω) (X : Ω → ℝ) (t : ℝ) : ℂ :=
  ∫ ω, Complex.exp (((t * X ω : ℝ) : ℂ) * Complex.I) ∂μ

theorem testedCharacteristic_eq_charFun {X : Ω → ℝ} (hX : Measurable X) (t : ℝ) :
    testedCharacteristic μ X t = charFun (μ.map X) t := by
  have hcont : Continuous (fun x : ℝ ↦ Complex.exp (((t * x : ℝ) : ℂ) * Complex.I)) :=
    unit_phase_lipschitz.continuous.comp (continuous_const.mul continuous_id)
  rw [charFun_apply_real]
  simpa only [testedCharacteristic, Complex.ofReal_mul] using
    (integral_map (μ := μ) hX.aemeasurable hcont.aestronglyMeasurable).symm

/-- An `L¹` error bound controls the characteristic functions on a
common noise space. -/
theorem norm_testedCharacteristic_sub_le [IsFiniteMeasure μ]
    {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hsub : Integrable (fun ω ↦ X ω - Y ω) μ) (t : ℝ) :
    ‖testedCharacteristic μ X t - testedCharacteristic μ Y t‖ ≤
      |t| * ∫ ω, |X ω - Y ω| ∂μ := by
  let phase (U : Ω → ℝ) (ω : Ω) : ℂ :=
    Complex.exp (((t * U ω : ℝ) : ℂ) * Complex.I)
  have hphase (U : Ω → ℝ) (hU : Measurable U) : Integrable (phase U) μ := by
    refine (integrable_const (1 : ℝ)).mono' ?_ (Eventually.of_forall fun ω ↦ ?_)
    · exact (unit_phase_lipschitz.continuous.measurable.comp (measurable_const.mul hU)
        ).aestronglyMeasurable
    · exact (Complex.norm_exp_ofReal_mul_I (t * U ω)).le
  have hnorm (ω : Ω) : ‖phase X ω - phase Y ω‖ ≤ |t| * |X ω - Y ω| := by
    have h := unit_phase_lipschitz.dist_le_mul (t * X ω) (t * Y ω)
    simpa only [phase, dist_eq_norm, NNReal.coe_one, one_mul, Real.norm_eq_abs, ← mul_sub,
      abs_mul] using h
  change ‖(∫ ω, phase X ω ∂μ) - ∫ ω, phase Y ω ∂μ‖ ≤ _
  rw [← integral_sub (hphase X hX) (hphase Y hY), ← integral_const_mul]
  exact norm_integral_le_of_norm_le (hsub.abs.const_mul |t|)
    (Eventually.of_forall hnorm)

/-- The characteristic function of the centered Gaussian with variance `v`. -/
def centeredGaussianChar (v t : ℝ) : ℂ :=
  Complex.exp ((-(v * t ^ 2) / 2 : ℝ) : ℂ)

/-- The external Gaussian method of moments, including the zero-variance case.
The moments on the right are given by Wick's pair-partition formula. -/
def GaussianMomentCriterion (μ : Measure Ω) : Prop :=
  ∀ (X : ℕ → Ω → ℝ) (v : ℝ), 0 ≤ v →
    (∀ n, Measurable (X n)) →
    (∀ n r : ℕ, Integrable (fun ω ↦ X n ω ^ r) μ) →
    (∀ r : ℕ, Tendsto (fun n ↦ ∫ ω, X n ω ^ r ∂μ) atTop (𝓝 (gaussianPairMoment v r))) →
    ∀ t : ℝ, Tendsto (fun n ↦ testedCharacteristic μ (X n) t) atTop (𝓝 (centeredGaussianChar v t))

/-- Gaussian approximation of a block, uniformly in the period.
If uniformity fails, select a counterexample sequence and then extract
a subsequence along which the bounded variances converge. -/
theorem uniform_gaussian_of_cumulants {ι P : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {X : ι → P → Ω → ℝ} {cumulant : ι → P → ℕ → ℝ} {C : ℝ}
    (method : GaussianMomentCriterion μ)
    (hX : ∀ i p, Measurable (X i p)) (hint : ∀ i p (r : ℕ), Integrable (fun ω ↦ X i p ω ^ r) μ)
    (hmean : ∀ i p, cumulant i p 1 = 0)
    (hvariance : ∀ i p, cumulant i p 2 ∈ Icc 0 C)
    (hhigher : ∀ k ≥ 3, ∀ δ > 0, ∀ᶠ i in l, ∀ p, |cumulant i p k| < δ)
    (hmoment : ∀ i p r, (∫ ω, X i p ω ^ r ∂μ) =
      ∑ blocks ∈ slotPartitions r, ∏ B ∈ blocks, cumulant i p B.card)
    (t : ℝ) :
    ∀ η > 0, ∀ᶠ i in l, ∀ p,
      ‖testedCharacteristic μ (X i p) t - centeredGaussianChar (cumulant i p 2) t‖ < η := by
  intro η hη
  by_contra hf
  have hbad : ∃ᶠ i in l, ∃ p,
      η ≤ ‖testedCharacteristic μ (X i p) t - centeredGaussianChar (cumulant i p 2) t‖ := by
    rw [Filter.Frequently]
    simpa only [not_exists, not_le] using hf
  obtain ⟨index, hindex, hi⟩ := exists_seq_forall_of_frequently hbad
  choose period hperiod using hi
  obtain ⟨v, hv, sub, hsub, hvlim⟩ :=
    isCompact_Icc.tendsto_subseq (fun n ↦ hvariance (index n) (period n))
  let Z (n : ℕ) := X (index (sub n)) (period (sub n))
  let c (n k : ℕ) := cumulant (index (sub n)) (period (sub n)) k
  have hhigh (k : ℕ) (hk : 3 ≤ k) : Tendsto (fun n ↦ c n k) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro δ hδ
    filter_upwards [(hindex.comp hsub.tendsto_atTop).eventually (hhigher k hk δ hδ)] with n hn
    simpa only [c, dist_eq_norm, sub_zero, Real.norm_eq_abs] using hn (period (sub n))
  have hMoments (r : ℕ) : Tendsto (fun n ↦ ∫ ω, Z n ω ^ r ∂μ) atTop
      (𝓝 (gaussianPairMoment v r)) :=
    tendsto_moment_of_cumulants (fun n ↦ hmean _ _) hvlim hhigh (fun n r ↦ hmoment _ _ r) r
  have hChar := method Z v hv.1 (fun n ↦ hX _ _) (fun n r ↦ hint _ _ r) hMoments t
  have hcont : Continuous fun (s : ℝ) ↦ centeredGaussianChar s t :=
    Complex.continuous_exp.comp (Complex.continuous_ofReal.comp
      ((continuous_id.mul continuous_const).neg.div_const 2))
  have hGauss := hcont.continuousAt.tendsto.comp hvlim
  have hdist := (hChar.sub hGauss).norm
  simp only [sub_self, norm_zero] at hdist
  obtain ⟨n, hn⟩ := (hdist.eventually (Iio_mem_nhds hη)).exists
  exact (not_lt_of_ge (hperiod (sub n))) hn

/-- The characteristic function of the full tested field is obtained
by taking the fixed-block limit and then removing the block cutoff.
All comparison bounds are uniform in the period parameter `P`. -/
theorem uniform_testedCharacteristic_of_degreeBlocks [IsFiniteMeasure μ]
    {ι P : Type*} {l : Filter ι} {t : ℝ} {a b : ℕ → ℝ}
    {X : ι → P → Ω → ℝ} {block : ℕ → ι → P → Ω → ℝ}
    {model : ι → P → ℂ}
    (hX : ∀ i p, Measurable (X i p)) (hblock : ∀ K i p, Measurable (block K i p))
    (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 0))
    (htail : ∀ K, ∀ᶠ i in l, ∀ p, Integrable (fun ω ↦ X i p ω - block K i p ω) μ ∧
      (∫ ω, |X i p ω - block K i p ω| ∂μ) ≤ a K)
    (hmodel : ∀ K η, 0 < η → ∀ᶠ i in l, ∀ p,
      ‖testedCharacteristic μ (block K i p) t - model i p‖ ≤ b K + η) :
    ∀ η > 0, ∀ᶠ i in l, ∀ p, ‖testedCharacteristic μ (X i p) t - model i p‖ < η := by
  intro η hη
  have hab := (ha.const_mul |t|).add hb
  simp only [mul_zero, add_zero] at hab
  obtain ⟨K, hK⟩ := (hab.eventually (Iio_mem_nhds (half_pos hη))).exists
  filter_upwards [htail K, hmodel K (η / 2) (half_pos hη)] with i hi hm p
  have hA := (norm_testedCharacteristic_sub_le (hX i p) (hblock K i p) (hi p).1 t
    ).trans (mul_le_mul_of_nonneg_left (hi p).2 (abs_nonneg t))
  have hB := hm p
  change |t| * a K + b K < η / 2 at hK
  have hsum := dist_triangle (testedCharacteristic μ (X i p) t)
    (testedCharacteristic μ (block K i p) t) (model i p)
  simp only [dist_eq_norm] at hsum
  exact hsum.trans_lt (by linarith)

/-- On nonnegative variances, the centered Gaussian characteristic
function is Lipschitz with constant `t²/2`. -/
theorem norm_centeredGaussianChar_sub_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (t : ℝ) :
    ‖centeredGaussianChar u t - centeredGaussianChar v t‖ ≤ (t ^ 2 / 2) * |u - v| := by
  have hu' : -(u * t ^ 2) / 2 ∈ Iic (0 : ℝ) := by
    change -(u * t ^ 2) / 2 ≤ 0
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by norm_num)
  have hv' : -(v * t ^ 2) / 2 ∈ Iic (0 : ℝ) := by
    change -(v * t ^ 2) / 2 ≤ 0
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by norm_num)
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun x _ ↦ Real.differentiable_exp x)
    (fun x hx ↦ by
      rw [Real.deriv_exp, Real.norm_of_nonneg (Real.exp_nonneg x)]
      exact Real.exp_le_one_iff.mpr hx)
    (convex_Iic (0 : ℝ)) hv' hu'
  rw [centeredGaussianChar, centeredGaussianChar, ← Complex.ofReal_exp, ← Complex.ofReal_exp,
    ← Complex.ofReal_sub, Complex.norm_real]
  refine h.trans_eq ?_
  rw [one_mul, Real.norm_eq_abs]
  rw [show -(u * t ^ 2) / 2 - -(v * t ^ 2) / 2 = -(t ^ 2 / 2) * (u - v) by ring,
    abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ t ^ 2 / 2)]

/-- Uniform Gaussian identification for the full tested field from fixed
blocks, the degree-tail estimate, and the full covariance comparison. -/
theorem uniform_gaussian_of_degreeBlocks [IsFiniteMeasure μ]
    {ι P : Type*} {l : Filter ι} {t : ℝ} {a b : ℕ → ℝ}
    {X : ι → P → Ω → ℝ} {block : ℕ → ι → P → Ω → ℝ}
    {vBlock : ℕ → ι → P → ℝ} {vFull vModel : ι → P → ℝ}
    (hX : ∀ i p, Measurable (X i p)) (hblock : ∀ K i p, Measurable (block K i p))
    (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 0))
    (htail : ∀ K, ∀ᶠ i in l, ∀ p, Integrable (fun ω ↦ X i p ω - block K i p ω) μ ∧
      (∫ ω, |X i p ω - block K i p ω| ∂μ) ≤ a K)
    (hvar : ∀ K, ∀ᶠ i in l, ∀ p,
      0 ≤ vBlock K i p ∧ 0 ≤ vModel i p ∧ |vBlock K i p - vFull i p| ≤ b K)
    (hvarLimit : ∀ η > 0, ∀ᶠ i in l, ∀ p, |vFull i p - vModel i p| < η)
    (hblockLimit : ∀ K η, 0 < η → ∀ᶠ i in l, ∀ p,
      ‖testedCharacteristic μ (block K i p) t - centeredGaussianChar (vBlock K i p) t‖ < η) :
    ∀ η > 0, ∀ᶠ i in l, ∀ p,
      ‖testedCharacteristic μ (X i p) t - centeredGaussianChar (vModel i p) t‖ < η := by
  let A := t ^ 2 / 2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hlim := hb.const_mul A
  rw [mul_zero] at hlim
  refine uniform_testedCharacteristic_of_degreeBlocks hX hblock ha hlim htail ?_
  intro K η hη
  have hparam : 0 < η / (2 * (A + 1)) := by positivity
  filter_upwards [hblockLimit K (η / 2) (half_pos hη), hvar K, hvarLimit _ hparam]
    with i hi hv hV p
  obtain ⟨hb0, hm0, hcov⟩ := hv p
  have hmodel := norm_centeredGaussianChar_sub_le hb0 hm0 t
  have habs : |vBlock K i p - vModel i p| ≤ b K + η / (2 * (A + 1)) :=
    (abs_sub_le (vBlock K i p) (vFull i p) (vModel i p)).trans <|
      add_le_add hcov (hV p).le
  have hfactor : A * (η / (2 * (A + 1))) ≤ η / 2 := by
    have hden : 0 < 2 * (A + 1) := by positivity
    rw [← mul_div_assoc, div_le_iff₀ hden]
    nlinarith
  have hGauss := hmodel.trans (mul_le_mul_of_nonneg_left habs hA)
  change _ ≤ A * (b K + η / (2 * (A + 1))) at hGauss
  rw [mul_add] at hGauss
  have hsum := dist_triangle (testedCharacteristic μ (block K i p) t)
    (centeredGaussianChar (vBlock K i p) t) (centeredGaussianChar (vModel i p) t)
  simp only [dist_eq_norm] at hsum
  exact hsum.trans (by linarith [hi p])

end Phase

end PAM4D
