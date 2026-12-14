import FixedMass.QuadraticTightnessTerminalCumulants
import FixedMass.MicroscopicNoiseLocality
import FixedMass.TorusSpatialReflection
import PAM4D.L2ProductMarginal
import Mathlib.MeasureTheory.Integral.Prod

/-!
# First relative moment in a tested covariance

A stationary covariance kernel in relative coordinates may be replaced
by its diagonal mass, with a bound given by its first absolute moment.
The statement applies to the four test factors of the mixed and self
covariances and is independent of which slots are noise insertions.
-/

open Asymptotics Filter Function MeasureTheory PAM4D ProbabilityTheory
open scoped Asymptotics BigOperators ENNReal InnerProductSpace NNReal Topology

namespace FixedMass
noncomputable section

private theorem norm_finset_product_sub_le {J : Type*} (s : Finset J) (a b : J → ℂ)
    {B : ℝ} (hB : 1 ≤ B) (ha : ∀ i, ‖a i‖ ≤ B) (hb : ∀ i, ‖b i‖ ≤ B) :
    ‖(∏ i ∈ s, a i) - ∏ i ∈ s, b i‖ ≤ B ^ s.card * ∑ i ∈ s, ‖a i - b i‖ := by
  classical
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj hRec =>
    let A := ∏ i ∈ s, a i
    let C := ∏ i ∈ s, b i
    let D := ∑ i ∈ s, ‖a i - b i‖
    have hA : ‖A‖ ≤ B ^ s.card := by
      refine (Finset.norm_prod_le _ _).trans ((Finset.prod_le_prod (fun _ _ ↦ norm_nonneg _)
        (fun i _ ↦ ha i)).trans_eq ?_)
      simp
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.card_insert_of_not_mem hj, Finset.sum_insert hj]
    change ‖a j * A - b j * C‖ ≤ B ^ (s.card + 1) * (‖a j - b j‖ + D)
    rw [show a j * A - b j * C = (a j - b j) * A + b j * (A - C) by ring]
    calc
      _ ≤ ‖a j - b j‖ * ‖A‖ + ‖b j‖ * ‖A - C‖ := by
        simpa only [norm_mul] using norm_add_le ((a j - b j) * A) (b j * (A - C))
      _ ≤ ‖a j - b j‖ * B ^ s.card + B * (B ^ s.card * D) :=
        add_le_add (mul_le_mul_of_nonneg_left hA (norm_nonneg _))
          (mul_le_mul (hb j) hRec (norm_nonneg _) hB₀)
      _ ≤ ‖a j - b j‖ * (B ^ s.card * B) + B * (B ^ s.card * D) :=
        add_le_add_right (mul_le_mul_of_nonneg_left
          (le_mul_of_one_le_right (pow_nonneg hB₀ _) hB) (norm_nonneg _)) _
      _ = _ := by rw [pow_succ]; ring

/-- Quantitative diagonal replacement for a covariance in relative
coordinates `z` around a common point `x`. -/
theorem norm_relativeCovariance_sub_diagonal_le
    {T J : Type*} [NormedAddCommGroup T] [MeasurableSpace T] [BorelSpace T]
    [SecondCountableTopology T] [Fintype J]
    (μ : Measure (J → T)) [SFinite μ] (ν : Measure T) [IsProbabilityMeasure ν]
    (ρ : (J → T) → ℂ) (hρ : Measurable ρ) (hρI : Integrable ρ μ)
    (f : J → T → ℂ) {A : ℝ≥0} (hLip : ∀ j, LipschitzWith A (f j))
    {B : ℝ} (hB : 1 ≤ B) (hBound : ∀ j x, ‖f j x‖ ≤ B)
    (hMoment : Integrable (fun z ↦ ‖ρ z‖ * ∑ j : J, ‖z j‖) μ) :
    ‖(∫ z, ρ z.1 * ∏ j : J, f j (z.2 + z.1 j) ∂μ.prod ν) -
      (∫ z, ρ z ∂μ) * (∫ x, ∏ j : J, f j x ∂ν)‖ ≤
      B ^ Fintype.card J * (A : ℝ) * (∫ z, ‖ρ z‖ * ∑ j : J, ‖z j‖ ∂μ) := by
  classical
  let F (z : (J → T) × T) := ρ z.1 * ∏ j : J, f j (z.2 + z.1 j)
  let G (z : (J → T) × T) := ρ z.1 * ∏ j : J, f j z.2
  let M (z : J → T) := ‖ρ z‖ * ∑ j : J, ‖z j‖
  let C := B ^ Fintype.card J * (A : ℝ)
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have hProduct (x : T) (z : J → T) : ‖∏ j : J, f j (x + z j)‖ ≤ B ^ Fintype.card J := by
    refine (Finset.norm_prod_le _ _).trans ((Finset.prod_le_prod (fun _ _ ↦ norm_nonneg _)
      (fun j _ ↦ hBound j _)).trans_eq ?_)
    simp
  have hFMeas : Measurable F := (hρ.comp measurable_fst).mul (Finset.measurable_prod _
    fun j _ ↦ (hLip j).continuous.measurable.comp
      (measurable_snd.add ((measurable_pi_apply j).comp measurable_fst)))
  have hGMeas : Measurable G := (hρ.comp measurable_fst).mul (Finset.measurable_prod _
    fun j _ ↦ (hLip j).continuous.measurable.comp measurable_snd)
  have hDom : Integrable (fun z : (J → T) × T ↦ ‖ρ z.1‖ * B ^ Fintype.card J) (μ.prod ν) :=
    hρI.norm.mul_prod (integrable_const _)
  have hFI : Integrable F (μ.prod ν) := hDom.mono' hFMeas.aestronglyMeasurable
    (ae_of_all _ fun z ↦ by
      change ‖ρ z.1 * ∏ j : J, f j (z.2 + z.1 j)‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hProduct z.2 z.1) (norm_nonneg _))
  have hGI : Integrable G (μ.prod ν) := hDom.mono' hGMeas.aestronglyMeasurable
    (ae_of_all _ fun z ↦ by
      change ‖ρ z.1 * ∏ j : J, f j z.2‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (by simpa only [add_zero] using hProduct z.2 (fun _ ↦ 0))
        (norm_nonneg _))
  have hRate (z : (J → T) × T) : ‖F z - G z‖ ≤ C * M z.1 := by
    change ‖ρ z.1 * _ - ρ z.1 * _‖ ≤ _
    rw [← mul_sub, norm_mul]
    have hDiff (j : J) : ‖f j (z.2 + z.1 j) - f j z.2‖ ≤ (A : ℝ) * ‖z.1 j‖ := by
      simpa only [dist_eq_norm, add_sub_cancel_left] using (hLip j).dist_le_mul (z.2 + z.1 j) z.2
    have hSub : ‖(∏ j : J, f j (z.2 + z.1 j)) - ∏ j : J, f j z.2‖ ≤
        B ^ Fintype.card J * ∑ j : J, ‖f j (z.2 + z.1 j) - f j z.2‖ := by
      simpa only [Finset.card_univ] using norm_finset_product_sub_le Finset.univ
        (fun j ↦ f j (z.2 + z.1 j)) (fun j ↦ f j z.2) hB (fun j ↦ hBound j _) (fun j ↦ hBound j _)
    calc
      _ ≤ ‖ρ z.1‖ * (B ^ Fintype.card J * ∑ j : J, ‖f j (z.2 + z.1 j) - f j z.2‖) :=
        mul_le_mul_of_nonneg_left hSub (norm_nonneg _)
      _ ≤ ‖ρ z.1‖ * (B ^ Fintype.card J * ∑ j : J, (A : ℝ) * ‖z.1 j‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun j _ ↦ hDiff j) (pow_nonneg hB₀ _)) (norm_nonneg _)
      _ = _ := by rw [← Finset.mul_sum]; dsimp only [C, M]; ring
  have hMI : Integrable (fun z : (J → T) × T ↦ C * M z.1) (μ.prod ν) := by
    simpa only [mul_one] using (hMoment.const_mul C).mul_prod (integrable_const (1 : ℝ))
  have hGInt : (∫ z, G z ∂μ.prod ν) = (∫ z, ρ z ∂μ) * ∫ x, ∏ j : J, f j x ∂ν :=
    integral_prod_mul ρ (fun x ↦ ∏ j : J, f j x)
  change ‖(∫ z, F z ∂μ.prod ν) - _‖ ≤ C * ∫ z, M z ∂μ
  rw [← hGInt, ← integral_sub hFI hGI]
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono (hFI.sub hGI).norm hMI hRate).trans_eq ?_)
  rw [integral_const_mul, integral_fun_fst]
  simp [measureReal_def]

/-- Stationarity and Haar translation put the tested physical kernel in
relative coordinates without a change in its integral. -/
theorem stationaryKernel_tested_eq_relative
    {T J : Type*} [NormedAddCommGroup T] [MeasurableSpace T] [BorelSpace T]
    [SecondCountableTopology T] [Fintype J]
    (ν : Measure T) [IsProbabilityMeasure ν] [ν.IsAddLeftInvariant]
    (κ : (J → T) × T → ℂ) (hκ : Measurable κ)
    (hStationary : ∀ a z x, κ (fun j ↦ a + z j, a + x) = κ (z, x))
    (hκI : Integrable κ ((Measure.pi fun _ : J ↦ ν).prod ν))
    (hRelative : Integrable (fun z ↦ κ (z, 0)) (Measure.pi fun _ : J ↦ ν))
    (f : J → T → ℂ) (hf : ∀ j, Measurable (f j))
    {B : ℝ} (hBound : ∀ j x, ‖f j x‖ ≤ B) :
    (∫ z, κ z * ∏ j : J, f j (z.1 j) ∂(Measure.pi fun _ : J ↦ ν).prod ν) =
      ∫ z, κ (z.1, 0) * ∏ j : J, f j (z.2 + z.1 j) ∂(Measure.pi fun _ : J ↦ ν).prod ν := by
  let μ : Measure (J → T) := Measure.pi fun _ : J ↦ ν
  let F (z : (J → T) × T) := κ z * ∏ j : J, f j (z.1 j)
  let G (z : (J → T) × T) := κ (z.1, 0) * ∏ j : J, f j (z.2 + z.1 j)
  have hProd (z : J → T) : ‖∏ j : J, f j (z j)‖ ≤ B ^ Fintype.card J := by
    refine (Finset.norm_prod_le _ _).trans ((Finset.prod_le_prod (fun _ _ ↦ norm_nonneg _)
      (fun j _ ↦ hBound j _)).trans_eq ?_)
    simp
  have hFM : Measurable F := hκ.mul (Finset.measurable_prod _
    fun j _ ↦ (hf j).comp ((measurable_pi_apply j).comp measurable_fst))
  have hGM : Measurable G :=
    (hκ.comp (measurable_fst.prodMk measurable_const)).mul (Finset.measurable_prod _
      fun j _ ↦ (hf j).comp (measurable_snd.add ((measurable_pi_apply j).comp measurable_fst)))
  have hFI : Integrable F (μ.prod ν) :=
    (hκI.norm.const_mul (B ^ Fintype.card J)).mono' hFM.aestronglyMeasurable
      (ae_of_all _ fun z ↦ by
        change ‖κ z * ∏ j : J, f j (z.1 j)‖ ≤ B ^ Fintype.card J * ‖κ z‖
        rw [norm_mul, mul_comm (B ^ Fintype.card J)]
        exact mul_le_mul_of_nonneg_left (hProd z.1) (norm_nonneg _))
  have hDom : Integrable (fun z : (J → T) × T ↦ ‖κ (z.1, 0)‖ * B ^ Fintype.card J) (μ.prod ν) :=
    hRelative.norm.mul_prod (integrable_const _)
  have hGI : Integrable G (μ.prod ν) := hDom.mono' hGM.aestronglyMeasurable
    (ae_of_all _ fun z ↦ by
      change ‖κ (z.1, 0) * ∏ j : J, f j (z.2 + z.1 j)‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hProd (fun j ↦ z.2 + z.1 j)) (norm_nonneg _))
  change (∫ z, F z ∂μ.prod ν) = ∫ z, G z ∂μ.prod ν
  rw [integral_prod_symm _ hFI, integral_prod_symm _ hGI]
  apply integral_congr_ae
  exact ae_of_all _ fun x ↦ by
    have hShift : MeasurePreserving (fun z : J → T ↦ fun j ↦ x + z j) μ μ :=
      measurePreserving_pi (fun _ : J ↦ ν) (fun _ : J ↦ ν) (fun _ ↦ measurePreserving_add_left ν x)
    have hInner : Measurable (fun z : J → T ↦ F (z, x)) :=
      hFM.comp (measurable_id.prodMk measurable_const)
    calc
      _ = ∫ z, F ((fun j ↦ x + z j), x) ∂μ := by
        rw [← integral_map hShift.measurable.aemeasurable hInner.aestronglyMeasurable, hShift.map_eq]
      _ = _ := by
        apply integral_congr_ae
        exact ae_of_all _ fun z ↦ by
          have h := hStationary x z 0
          simp only [add_zero] at h
          simp only [F, G, h]

/-- Diagonal masses and vanishing normalized first relative moments
determine the limit of each fixed covariance test. -/
theorem tendsto_relativeCovariance_normalized_diagonal
    {T J ι : Type*} [NormedAddCommGroup T] [MeasurableSpace T] [BorelSpace T]
    [SecondCountableTopology T] [Fintype J]
    (μ : Measure (J → T)) [SFinite μ] (ν : Measure T) [IsProbabilityMeasure ν]
    {l : Filter ι} (a : ι → ℝ) (ha : ∀ᶠ i in l, 0 ≤ a i)
    (ρ : ι → (J → T) → ℂ) (hρ : ∀ i, Measurable (ρ i)) (hρI : ∀ i, Integrable (ρ i) μ)
    (f : J → T → ℂ) {A : ℝ≥0} (hLip : ∀ j, LipschitzWith A (f j))
    {B : ℝ} (hB : 1 ≤ B) (hBound : ∀ j x, ‖f j x‖ ≤ B)
    (hMoment : ∀ i, Integrable (fun z ↦ ‖ρ i z‖ * ∑ j : J, ‖z j‖) μ)
    {c : ℂ} (hMass : Tendsto (fun i ↦ (a i : ℂ) * ∫ z, ρ i z ∂μ) l (𝓝 c))
    (hError : Tendsto (fun i ↦ a i * ∫ z, ‖ρ i z‖ * ∑ j : J, ‖z j‖ ∂μ) l (𝓝 0)) :
    Tendsto (fun i ↦ (a i : ℂ) *
      ∫ z, ρ i z.1 * ∏ j : J, f j (z.2 + z.1 j) ∂μ.prod ν) l
      (𝓝 (c * ∫ x, ∏ j : J, f j x ∂ν)) := by
  let F i := ∫ z, ρ i z.1 * ∏ j : J, f j (z.2 + z.1 j) ∂μ.prod ν
  let G := ∫ x, ∏ j : J, f j x ∂ν
  let cᵢ i := ∫ z, ρ i z ∂μ
  let R i := (a i : ℂ) * (F i - cᵢ i * G)
  have hR : Tendsto R l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have h := hError.const_mul (B ^ Fintype.card J * (A : ℝ))
    simp only [mul_zero] at h
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h
    filter_upwards [ha] with i hi
    have hBound' := norm_relativeCovariance_sub_diagonal_le μ ν (ρ i) (hρ i) (hρI i)
      f hLip hB hBound (hMoment i)
    dsimp only [R]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hi]
    exact (mul_le_mul_of_nonneg_left hBound' hi).trans_eq (by ring)
  have h := hR.add (hMass.mul_const G)
  simp only [zero_add] at h
  refine h.congr ?_
  intro i
  dsimp only [F, R, cᵢ, G]
  ring

theorem tendsto_terminalRadius_single_log_weight (d : ℕ) :
    Tendsto (fun ε ↦ finalRadius (logCutoff ε) * (1 + Real.log (logCutoff ε)) ^ d)
      cutoffFilter (𝓝 0) := by
  have hL : Tendsto logCutoff cutoffFilter atTop := by
    have h : Tendsto (fun ε : ℝ ↦ -Real.log ε) cutoffFilter atTop :=
      tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
    exact h.congr fun ε ↦ by simp only [logCutoff, one_div, Real.log_inv]
  have hLog :
      (fun L : ℝ ↦ Real.log L ^ d) =o[atTop] (fun L ↦ L ^ (1 / 16 : ℝ)) := by
    simpa only [Real.rpow_natCast] using
      isLittleO_log_rpow_rpow_atTop (d : ℝ) (by norm_num : (0 : ℝ) < 1 / 16)
  have hPlus :
      (fun L : ℝ ↦ (1 + Real.log L) ^ d) =O[atTop] (fun L ↦ Real.log L ^ d) := by
    apply IsBigO.of_bound ((2 : ℝ) ^ d)
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)] with L hL₁
    have h₀ : 0 ≤ Real.log L := zero_le_one.trans hL₁
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have h := (hPlus.trans_isLittleO hLog).tendsto_div_nhds_zero
  refine (h.comp hL).congr' ?_
  filter_upwards [hL.eventually_ge_atTop 0] with ε hε
  change (1 + Real.log (logCutoff ε)) ^ d / (logCutoff ε) ^ (1 / 16 : ℝ) = _
  rw [finalRadius, show (-1 / 16 : ℝ) = -(1 / 16) by ring, Real.rpow_neg hε, div_eq_mul_inv,
    mul_comm]

/-- In the manuscript's terminal regime a first relative moment of order
`g² r (1 + log L)^d` suffices for the diagonal replacement after
normalization by `g²`. -/
theorem tendsto_terminalCovariance_of_first_relative_moment
    {T J : Type*} [NormedAddCommGroup T] [MeasurableSpace T] [BorelSpace T]
    [SecondCountableTopology T] [Fintype J]
    (μ : Measure (J → T)) [SFinite μ] (ν : Measure T) [IsProbabilityMeasure ν]
    {strength : ℝ} (hstrength : 0 < strength)
    (ρ : ℝ → (J → T) → ℂ) (hρ : ∀ i, Measurable (ρ i)) (hρI : ∀ i, Integrable (ρ i) μ)
    (f : J → T → ℂ) {A : ℝ≥0} (hLip : ∀ j, LipschitzWith A (f j))
    {B : ℝ} (hB : 1 ≤ B) (hBound : ∀ j x, ‖f j x‖ ≤ B)
    (hMoment : ∀ i, Integrable (fun z ↦ ‖ρ i z‖ * ∑ j : J, ‖z j‖) μ)
    {c : ℂ} (hMass : Tendsto (fun ε ↦ (((coupling strength ε) ^ 2)⁻¹ : ℝ) *
      ∫ z, ρ ε z ∂μ) cutoffFilter (𝓝 c))
    (D : ℝ) (d : ℕ) (hMomentBound : ∀ᶠ ε in cutoffFilter,
      (∫ z, ‖ρ ε z‖ * ∑ j : J, ‖z j‖ ∂μ) ≤
        (coupling strength ε) ^ 2 *
          (D * (finalRadius (logCutoff ε) * (1 + Real.log (logCutoff ε)) ^ d))) :
    Tendsto (fun ε ↦ (((coupling strength ε) ^ 2)⁻¹ : ℝ) *
      ∫ z, ρ ε z.1 * ∏ j : J, f j (z.2 + z.1 j) ∂μ.prod ν) cutoffFilter
      (𝓝 (c * ∫ x, ∏ j : J, f j x ∂ν)) := by
  let a (ε : ℝ) := ((coupling strength ε) ^ 2)⁻¹
  have ha (ε : ℝ) : 0 ≤ a ε := inv_nonneg.mpr (sq_nonneg _)
  have hErr : Tendsto (fun ε ↦ a ε * ∫ z, ‖ρ ε z‖ * ∑ j : J, ‖z j‖ ∂μ)
      cutoffFilter (𝓝 0) := by
    have h := (tendsto_terminalRadius_single_log_weight d).const_mul D
    simp only [mul_zero] at h
    refine squeeze_zero' (Eventually.of_forall fun ε ↦ mul_nonneg (ha ε)
      (integral_nonneg (fun z ↦ mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)))) ?_ h
    filter_upwards [hMomentBound, coupling_eventually_pos_real_cutoff hstrength] with ε hi hgi
    refine (mul_le_mul_of_nonneg_left hi (ha ε)).trans_eq ?_
    dsimp only [a]
    rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hgi.ne'), one_mul]
  exact tendsto_relativeCovariance_normalized_diagonal μ ν a (Eventually.of_forall ha)
    ρ hρ hρI f hLip hB hBound hMoment hMass hErr

section HaarMollification

variable {T : Type*} [NormedAddCommGroup T] [MeasurableSpace T] [BorelSpace T]
    [SecondCountableTopology T] [CompactSpace T]
variable (ν : Measure T) [IsProbabilityMeasure ν]

/-- Haar convolution with a real mollifier, in the coordinates used to
express the smoothed microscopic-noise test. -/
def haarMollifiedScalar (φ f : C(T, ℝ)) (x : T) : ℝ :=
  ∫ y, φ y * f (x - y) ∂ν

theorem measurable_haarMollifiedScalar (φ f : C(T, ℝ)) :
    Measurable (haarMollifiedScalar ν φ f) := by
  have h : Continuous (fun p : T × T ↦ φ p.2 * f (p.1 - p.2)) :=
    (φ.continuous.comp continuous_snd).mul (f.continuous.comp (continuous_fst.sub continuous_snd))
  exact h.stronglyMeasurable.integral_prod_right'.measurable

omit [SecondCountableTopology T] in
private theorem haarMollifiedScalar_integrable (φ f : C(T, ℝ)) (x : T) :
    Integrable (fun y ↦ φ y * f (x - y)) ν :=
  (φ.continuous.mul (f.continuous.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem haarMollifiedScalar_memLp (φ f : C(T, ℝ))
    (hφ : ∀ x, 0 ≤ φ x) (hMass : (∫ x, φ x ∂ν) = 1) :
    MemLp (haarMollifiedScalar ν φ f) 2 ν := by
  apply MemLp.of_bound (measurable_haarMollifiedScalar ν φ f).aestronglyMeasurable ‖f‖
  exact ae_of_all _ fun x ↦ by
    have hI : Integrable (fun y ↦ φ y * ‖f‖) ν :=
      (φ.continuous.mul continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    calc
      _ ≤ ∫ y, ‖φ y * f (x - y)‖ ∂ν := norm_integral_le_integral_norm _
      _ ≤ ∫ y, φ y * ‖f‖ ∂ν := integral_mono
        (haarMollifiedScalar_integrable ν φ f x).norm hI (fun y ↦ by
          rw [norm_mul, Real.norm_of_nonneg (hφ y)]
          exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (hφ y))
      _ = _ := by rw [integral_mul_const, hMass, one_mul]

variable [ν.IsAddRightInvariant]

/-- Positive normalized Haar convolution is a contraction in L². -/
theorem integral_sq_haarMollifiedScalar_le (φ f : C(T, ℝ))
    (hφ : ∀ x, 0 ≤ φ x) (hMass : (∫ x, φ x ∂ν) = 1) :
    (∫ x, haarMollifiedScalar ν φ f x ^ 2 ∂ν) ≤ ∫ x, f x ^ 2 ∂ν := by
  let g := haarMollifiedScalar ν φ f
  let H (p : T × T) := φ p.2 * f (p.1 - p.2) ^ 2
  have hHC : Continuous H :=
    (φ.continuous.comp continuous_snd).mul ((f.continuous.comp (continuous_fst.sub continuous_snd)).pow 2)
  have hHI : Integrable H (ν.prod ν) :=
    hHC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace H)
  have hPoint (x : T) : g x ^ 2 ≤ ∫ y, H (x, y) ∂ν := by
    have hN : 0 ≤ ∫ y, φ y * (f (x - y) - g x) ^ 2 ∂ν :=
      integral_nonneg fun y ↦ mul_nonneg (hφ y) (sq_nonneg _)
    have hI : Integrable (fun y ↦ φ y * f (x - y) ^ 2) ν :=
      ((hHC.comp (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hFI := haarMollifiedScalar_integrable ν φ f x
    have hφI : Integrable φ ν := φ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hEq : (fun y ↦ φ y * (f (x - y) - g x) ^ 2) =
        fun y ↦ (φ y * f (x - y) ^ 2 - (2 * g x) * (φ y * f (x - y))) + (g x ^ 2) * φ y := by
      funext y
      ring
    have hAdd := integral_add (hI.sub (hFI.const_mul (2 * g x))) (hφI.const_mul (g x ^ 2))
    have hSub := integral_sub hI (hFI.const_mul (2 * g x))
    simp only [Pi.sub_apply] at hAdd hSub
    rw [hEq, hAdd, hSub, integral_const_mul, integral_const_mul, hMass] at hN
    change 0 ≤ (∫ y, H (x, y) ∂ν) - (2 * g x) * g x + g x ^ 2 * 1 at hN
    linarith only [hN]
  have hG := (haarMollifiedScalar_memLp ν φ f hφ hMass).integrable_sq
  refine (integral_mono hG hHI.integral_prod_left hPoint).trans_eq ?_
  rw [integral_integral_swap hHI]
  have hTranslate (y : T) : (∫ x, H (x, y) ∂ν) = φ y * ∫ x, f x ^ 2 ∂ν := by
    change (∫ x, φ y * f (x - y) ^ 2 ∂ν) = _
    rw [integral_const_mul]
    congr 1
    simpa only [sub_eq_add_neg] using (integral_add_right_eq_self (fun x ↦ f x ^ 2) (-y))
  simp_rw [hTranslate]
  rw [integral_mul_const, hMass, one_mul]

/-- The literal Haar L² test of the mollified noise. -/
def haarMollifiedScalarTest (φ f : C(T, ℝ))
    (hφ : ∀ x, 0 ≤ φ x) (hMass : (∫ x, φ x ∂ν) = 1) : Lp ℝ 2 ν :=
  (haarMollifiedScalar_memLp ν φ f hφ hMass).toLp _

theorem norm_haarMollifiedScalarTest_le (φ f : C(T, ℝ))
    (hφ : ∀ x, 0 ≤ φ x) (hMass : (∫ x, φ x ∂ν) = 1) :
    ‖haarMollifiedScalarTest ν φ f hφ hMass‖ ≤ ‖ContinuousMap.toLp 2 ν ℝ f‖ := by
  let g := haarMollifiedScalarTest ν φ f hφ hMass
  let v := ContinuousMap.toLp 2 ν ℝ f
  have hg : ⇑g =ᵐ[ν] haarMollifiedScalar ν φ f := MemLp.coeFn_toLp _
  have hv : ⇑v =ᵐ[ν] f := ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) ν f
  refine (sq_le_sq₀ (norm_nonneg g) (norm_nonneg v)).mp ?_
  rw [realL2_norm_sq_eq_integral g, realL2_norm_sq_eq_integral v,
    integral_congr_ae (hg.mono fun _ hx ↦ congrArg (fun r : ℝ ↦ r ^ 2) hx),
    integral_congr_ae (hv.mono fun _ hx ↦ congrArg (fun r : ℝ ↦ r ^ 2) hx)]
  exact integral_sq_haarMollifiedScalar_le ν φ f hφ hMass

/-- Localized white-noise moments retain square-root growth after
mollification of the scalar test. -/
theorem whiteNoise_haarMollified_even_abs_moment_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (W : WhiteNoiseLaw ν P) (φ f : C(T, ℝ))
    (hφ : ∀ x, 0 ≤ φ x) (hMass : (∫ x, φ x ∂ν) = 1) (n : ℕ) :
    (∫ ω, |W.evaluate (haarMollifiedScalarTest ν φ f hφ hMass) ω| ^ (2 * n) ∂P) ≤
      (Real.sqrt (2 * n) * ‖ContinuousMap.toLp 2 ν ℝ f‖) ^ (2 * n) :=
  (whiteNoise_terminal_even_abs_moment_le W (haarMollifiedScalarTest ν φ f hφ hMass) n).trans
    (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (norm_haarMollifiedScalarTest_le ν φ f hφ hMass)
        (Real.sqrt_nonneg _)) _)

end HaarMollification

/-- Averaging a jointly square-integrable white-noise field in the
physical variable commutes with the white-noise linear isometry. -/
theorem whiteNoise_productMarginal_eq
    {Ω X T : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace T]
    {P : Measure Ω} {μ : Measure X} {ν : Measure T} [SFinite P] [SFinite ν]
    (W : WhiteNoiseLaw μ P) (h : T → Lp ℝ 2 μ) (q : Lp ℝ 2 ν)
    (H : Lp ℝ 2 (P.prod ν))
    (hSection : ∀ᵐ x ∂ν, ∀ᵐ ω ∂P, H (ω, x) = W.evaluate (h x) ω)
    (hI : Integrable (fun x ↦ q x • h x) ν) :
    productRealL2Marginal q H = W.linearIsometry (∫ x, q x • h x ∂ν) := by
  let M := productRealL2Marginal q H
  let B := W.linearIsometry.toContinuousLinearMap
  change M = B (∫ x, q x • h x ∂ν)
  apply ext_inner_left ℝ
  intro Z
  let G (p : Ω × T) := Z p.1 * (q p.2 * H p)
  have hZq : MemLp (fun p : Ω × T ↦ Z p.1 * q p.2) 2 (P.prod ν) := by
    apply (memLp_two_iff_integrable_sq
      ((Lp.aestronglyMeasurable Z).fst.mul (Lp.aestronglyMeasurable q).snd)).mpr
    simpa only [Pi.mul_apply, mul_pow] using (Lp.memLp Z).integrable_sq.mul_prod (Lp.memLp q).integrable_sq
  have hG : Integrable G (P.prod ν) := by
    exact (hZq.integrable_mul (Lp.memLp H)).congr (ae_of_all _ fun p ↦ by
      change (Z p.1 * q p.2) * H p = Z p.1 * (q p.2 * H p)
      exact mul_assoc _ _ _)
  let L : Lp ℝ 2 μ →L[ℝ] ℝ := (innerSL ℝ Z).comp B
  have hL : ⟪Z, B (∫ x, q x • h x ∂ν)⟫_ℝ = ∫ x, q x * ⟪Z, W.linearIsometry (h x)⟫_ℝ ∂ν := by
    change L (∫ x, q x • h x ∂ν) = _
    rw [← L.integral_comp_comm hI]
    simp only [map_smul, smul_eq_mul, L, ContinuousLinearMap.comp_apply, innerSL_apply]
    rfl
  calc
    ⟪Z, M⟫_ℝ = ∫ ω, ∫ x, G (ω, x) ∂ν ∂P := by
      rw [MeasureTheory.L2.inner_def]
      apply integral_congr_ae
      filter_upwards [productRealL2Marginal_coe q H] with ω hω
      change ⟪Z ω, M ω⟫_ℝ = ∫ x, Z ω * (q x * H (ω, x)) ∂ν
      rw [RCLike.inner_apply, hω, integral_const_mul, mul_comm]
      simp
    _ = ∫ x, ∫ ω, G (ω, x) ∂P ∂ν := integral_integral_swap hG
    _ = ∫ x, q x * ⟪Z, W.linearIsometry (h x)⟫_ℝ ∂ν := by
      apply integral_congr_ae
      filter_upwards [hSection] with x hx
      rw [MeasureTheory.L2.inner_def, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [hx, W.linearIsometry_coeFn (h x)] with ω hω he
      change Z ω * (q x * H (ω, x)) = q x * ⟪Z ω, W.linearIsometry (h x) ω⟫_ℝ
      rw [RCLike.inner_apply, hω, he]
      simp only [RCLike.conj_to_real]
      ring
    _ = _ := hL.symm

/-- The literal spatial integral of the jointly measurable white-noise
version is itself the evaluation at the averaged physical test. -/
theorem ae_integral_whiteNoise_field_eq_evaluate
    {Ω X T : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace T]
    [TopologicalSpace T] [OpensMeasurableSpace T] [CompactSpace T]
    {P : Measure Ω} {μ : Measure X} {ν : Measure T} [IsProbabilityMeasure P] [IsFiniteMeasure ν]
    (W : WhiteNoiseLaw μ P) (h : T → Lp ℝ 2 μ) (hh : Continuous h) (q : Lp ℝ 2 ν)
    (ξ : Ω × T → ℝ) (hξ : Measurable ξ)
    (hEval : ∀ x, (fun ω ↦ ξ (ω, x)) =ᵐ[P] W.evaluate (h x))
    (hI : Integrable (fun x ↦ q x • h x) ν) :
    (fun ω ↦ ∫ x, q x * ξ (ω, x) ∂ν) =ᵐ[P] W.evaluate (∫ x, q x • h x ∂ν) := by
  have hMom (x : T) : Integrable (fun ω ↦ ξ (ω, x) ^ 2) P ∧
      (∫ ω, ξ (ω, x) ^ 2 ∂P) = ‖h x‖ ^ 2 := by
    refine ⟨(whiteNoise_terminal_memLp_two W (h x)).integrable_sq.congr
      ((hEval x).symm.mono fun _ he ↦ congrArg (fun r : ℝ ↦ r ^ 2) he), ?_⟩
    rw [integral_congr_ae ((hEval x).mono fun _ he ↦ congrArg (fun r : ℝ ↦ r ^ 2) he)]
    simpa only [pow_two, real_inner_self_eq_norm_mul_norm] using W.integral_noise_product (h x) (h x)
  have hYY : MemLp ξ 2 (P.prod ν) := by
    apply (memLp_two_iff_integrable_sq hξ.aestronglyMeasurable).2
    refine (integrable_prod_iff' (hξ.pow_const 2).aestronglyMeasurable).2
      ⟨ae_of_all _ fun x ↦ (hMom x).1, ?_⟩
    have hBound : Integrable (fun x ↦ ‖h x‖ ^ 2) ν :=
      (hh.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    exact hBound.congr (ae_of_all _ fun x ↦ by
      simp only [Real.norm_eq_abs, abs_pow, sq_abs, (hMom x).2])
  let H := hYY.toLp ξ
  have hH : ⇑H =ᵐ[P.prod ν] ξ := hYY.coeFn_toLp
  have hSwapped : ∀ᵐ p ∂ν.prod P, H (p.2, p.1) = ξ (p.2, p.1) :=
    (Measure.measurePreserving_swap (μ := ν) (ν := P)).quasiMeasurePreserving.ae hH
  have hCurry : ∀ᵐ x ∂ν, ∀ᵐ ω ∂P, H (ω, x) = ξ (ω, x) := Measure.ae_ae_of_ae_prod hSwapped
  have hSection : ∀ᵐ x ∂ν, ∀ᵐ ω ∂P, H (ω, x) = W.evaluate (h x) ω :=
    hCurry.mono fun x hx ↦ Filter.EventuallyEq.trans hx (hEval x)
  have hMarginal := productRealL2Marginal_coe q H
  rw [whiteNoise_productMarginal_eq W h q H hSection hI] at hMarginal
  refine (Filter.EventuallyEq.symm ?_).trans (W.linearIsometry_coeFn _)
  filter_upwards [hMarginal, Measure.ae_ae_of_ae_prod hH] with ω hω hξω
  exact hω.trans (integral_congr_ae (hξω.mono fun x hx ↦ by simp only [hx]))

/-- The spatial pairing of the actual mollified sample is an evaluation
of the same white noise against the averaged translated mollifier tests. -/
theorem ae_integral_mollified_actual_noise_test {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (φ : UnitTorusMollifier) {ε : ℝ} (hε : 0 < ε) (f : C(UnitTorus, ℝ)) :
    (fun ω ↦ ∫ x, f x * (φ.sample W ε ω x).re) =ᵐ[P]
      W.evaluate (∫ x, f x • φ.test hε x) := by
  let ν : Measure UnitTorus := volume
  let q := ContinuousMap.toLp 2 ν ℝ f
  let ξ (p : Ω × UnitTorus) := (φ.sample W ε p.1 p.2).re
  have hξ : Measurable ξ := by
    have h : Measurable (fun p : UnitTorus × Ω ↦ (φ.sample W ε p.2 p.1).re) :=
      measurable_uncurry_of_continuous_of_measurable
        (fun ω ↦ Complex.continuous_re.comp (φ.sample W ε ω).continuous)
        (fun x ↦ Complex.continuous_re.measurable.comp
          ((ContinuousMap.evalCLM ℂ x).continuous.measurable.comp (φ.measurable_sample W ε)))
    exact h.comp measurable_swap
  have hEval (x : UnitTorus) : (fun ω ↦ ξ (ω, x)) =ᵐ[P] W.evaluate (φ.test hε x) :=
    (φ.sample_ae W hε x).mono fun ω hω ↦ by
      change (φ.sample W ε ω x).re = _
      exact congrArg Complex.re hω
  have hq : ⇑q =ᵐ[ν] f := ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) ν f
  have hIF : Integrable (fun x ↦ f x • φ.test hε x) ν :=
    (f.continuous.smul (φ.continuous_test hε)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hI : Integrable (fun x ↦ q x • φ.test hε x) ν :=
    hIF.congr (hq.symm.mono fun x hx ↦ by simp only [hx])
  have h := ae_integral_whiteNoise_field_eq_evaluate W (φ.test hε) (φ.continuous_test hε) q
    ξ hξ hEval hI
  have hMean : (∫ x, q x • φ.test hε x ∂ν) = ∫ x, f x • φ.test hε x :=
    integral_congr_ae (hq.mono fun x hx ↦ by simp only [hx])
  rw [hMean] at h
  have hPair : (fun ω ↦ ∫ x, f x * (φ.sample W ε ω x).re) =ᵐ[P]
      (fun ω ↦ ∫ x, q x * ξ (ω, x) ∂ν) :=
    ae_of_all _ fun ω ↦ integral_congr_ae (hq.symm.mono fun x hx ↦ by simp only [ξ, hx])
  exact Filter.EventuallyEq.trans hPair h

local instance covarianceLocalization_unitTorusProbability :
    IsProbabilityMeasure (volume : Measure UnitTorus) where
  measure_univ := by rw [torusVolume4]; norm_num

local instance covarianceLocalization_unitTorusNegInvariant : (volume : Measure UnitTorus).IsNegInvariant :=
  ⟨measurePreserving_unitTorus_neg.map_eq⟩

private theorem UnitTorusMollifier.dilation_hasCompactSupport (φ : UnitTorusMollifier)
    {ε : ℝ} (hε : 0 < ε) : HasCompactSupport (realMollifierDilation4 ε φ.φ) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Coordinates 4) (ε * φ.radius))
  intro z hz
  apply Metric.mem_closedBall.mpr
  rw [dist_zero_right]
  exact le_of_not_gt fun h ↦ hz (realMollifierDilation4_support hε φ.support z h)

/-- The reflected periodic microscopic mollifier appearing in scalar
pairings of the continuous sample. -/
def UnitTorusMollifier.pairingProfile (φ : UnitTorusMollifier)
    {ε : ℝ} (hε : 0 < ε) : C(UnitTorus, ℝ) :=
  ⟨fun x ↦ torusRealMollifier 1 (realMollifierDilation4 ε φ.φ) (-x), by
    have hD : ContDiff ℝ 1 (realMollifierDilation4 ε φ.φ) :=
      contDiff_const.mul ((φ.smooth.of_le (by simp)).comp (contDiff_const.smul contDiff_id))
    obtain ⟨_, hLip⟩ := periodizedTorusRealMollifier_lipschitz le_rfl
      (mul_nonneg hε.le φ.radius_nonneg) hD (φ.dilation_hasCompactSupport hε)
      (realMollifierDilation4_support hε φ.support)
    exact hLip.continuous.comp continuous_neg⟩

theorem UnitTorusMollifier.pairingProfile_nonneg (φ : UnitTorusMollifier)
    {ε : ℝ} (hε : 0 < ε) (x : UnitTorus) : 0 ≤ φ.pairingProfile hε x := by
  change 0 ≤ torusRealMollifier 1 (realMollifierDilation4 ε φ.φ) (-x)
  unfold torusRealMollifier torusPeriodizedMollifier mollifierPeriodize
  rw [← Complex.ofReal_tsum, Complex.ofReal_re]
  exact tsum_nonneg fun k ↦ mul_nonneg (by positivity) (φ.nonneg _)

theorem UnitTorusMollifier.pairingProfile_mass (φ : UnitTorusMollifier)
    {ε : ℝ} (hε : 0 < ε) : (∫ x, φ.pairingProfile hε x) = 1 := by
  have hD : Continuous (realMollifierDilation4 ε φ.φ) :=
    continuous_const.mul (φ.smooth.continuous.comp (continuous_const.smul continuous_id))
  change (∫ x, torusRealMollifier 1 (realMollifierDilation4 ε φ.φ) (-x)) = 1
  rw [integral_neg_eq_self, torusRealMollifier_integral le_rfl (mul_nonneg hε.le φ.radius_nonneg)
    _ hD.measurable (hD.integrable_of_hasCompactSupport (φ.dilation_hasCompactSupport hε))
    (realMollifierDilation4_support hε φ.support), realMollifierDilation4_integral hε, φ.mass]

/-- The averaged translated test is exactly the Haar convolution with the
reflected periodic microscopic mollifier. -/
theorem UnitTorusMollifier.integral_smul_test_eq_haarMollifiedScalarTest
    (φ : UnitTorusMollifier) {ε : ℝ} (hε : 0 < ε) (f : C(UnitTorus, ℝ)) :
    (∫ x, f x • φ.test hε x) =
      haarMollifiedScalarTest volume (φ.pairingProfile hε) f
        (φ.pairingProfile_nonneg hε) (φ.pairingProfile_mass hε) := by
  let ν : Measure UnitTorus := volume
  letI : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (volume : Measure UnitTorus))
  letI : ν.IsNegInvariant := inferInstanceAs (volume : Measure UnitTorus).IsNegInvariant
  let κ := φ.pairingProfile hε
  let g := haarMollifiedScalarTest ν κ f (φ.pairingProfile_nonneg hε) (φ.pairingProfile_mass hε)
  change (∫ x, f x • φ.test hε x ∂ν) = g
  have hg : ⇑g =ᵐ[ν] haarMollifiedScalar ν κ f := MemLp.coeFn_toLp _
  have hI : Integrable (fun x ↦ f x • φ.test hε x) ν :=
    (f.continuous.smul (φ.continuous_test hε)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  apply ext_inner_left ℝ
  intro c
  let G (p : UnitTorus × UnitTorus) := f p.1 * (c p.2 * κ (p.2 - p.1))
  have hGB (p : UnitTorus × UnitTorus) : ‖G p‖ ≤ (‖f‖ * ‖κ‖) * ‖c p.2‖ := by
    dsimp only [G]
    rw [norm_mul, norm_mul, show ‖f‖ * ‖κ‖ * ‖c p.2‖ = ‖f‖ * (‖c p.2‖ * ‖κ‖) by ring]
    exact mul_le_mul (f.norm_coe_le_norm _) (mul_le_mul_of_nonneg_left (κ.norm_coe_le_norm _)
      (norm_nonneg _)) (by positivity) (norm_nonneg _)
  have hCI : Integrable (fun y ↦ ‖c y‖) ν :=
    ((Lp.memLp c).integrable (by norm_num)).norm
  have hGI : Integrable G (ν.prod ν) :=
    ((integrable_const (‖f‖ * ‖κ‖)).mul_prod hCI).mono'
      ((f.continuous.comp continuous_fst).aestronglyMeasurable.mul
        ((Lp.aestronglyMeasurable c).snd.mul
          (κ.continuous.comp (continuous_snd.sub continuous_fst)).aestronglyMeasurable))
      (ae_of_all _ hGB)
  have hSection (x : UnitTorus) : ⟪c, φ.test hε x⟫_ℝ = ∫ y, c y * κ (y - x) ∂ν := by
    rw [← Complex.ofReal_re ⟪c, φ.test hε x⟫_ℝ]
    change (φ.coordinateProfile hε c x).re = _
    rw [φ.coordinateProfile_re_eq]
    apply integral_congr_ae
    exact ae_of_all _ fun y ↦ by simp only [κ, UnitTorusMollifier.pairingProfile,
      ContinuousMap.coe_mk, neg_sub]
  calc
    ⟪c, ∫ x, f x • φ.test hε x ∂ν⟫_ℝ = ∫ x, f x * ⟪c, φ.test hε x⟫_ℝ ∂ν := by
      change (innerSL ℝ c) (∫ x, f x • φ.test hε x ∂ν) = _
      rw [← (innerSL ℝ c).integral_comp_comm hI]
      simp only [map_smul, smul_eq_mul, innerSL_apply]
    _ = ∫ x, ∫ y, G (x, y) ∂ν ∂ν := by
      apply integral_congr_ae
      exact ae_of_all _ fun x ↦ by simp only [G, hSection, integral_const_mul]
    _ = ∫ y, ∫ x, G (x, y) ∂ν ∂ν := integral_integral_swap hGI
    _ = ⟪c, g⟫_ℝ := by
      rw [MeasureTheory.L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hg] with y hy
      change (∫ x, f x * (c y * κ (y - x)) ∂ν) = ⟪c y, g y⟫_ℝ
      rw [RCLike.inner_apply, hy]
      simp only [RCLike.conj_to_real]
      rw [mul_comm (haarMollifiedScalar ν κ f y) (c y)]
      change (∫ x, f x * (c y * κ (y - x)) ∂ν) = c y * ∫ z, κ z * f (y - z) ∂ν
      rw [← integral_const_mul]
      have h := integral_sub_left_eq_self (fun x ↦ f x * (c y * κ (y - x))) ν y
      rw [← h]
      apply integral_congr_ae
      exact ae_of_all _ fun z ↦ by
        change f (y - z) * (c y * κ (y - (y - z))) = c y * (κ z * f (y - z))
        rw [sub_sub_cancel]
        ring

/-- The actual continuous microscopic sample has the tested even-moment
bound uniformly in the mollification parameter. -/
theorem integral_mollified_actual_noise_even_abs_moment_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) (φ : UnitTorusMollifier)
    {ε : ℝ} (hε : 0 < ε) (f : C(UnitTorus, ℝ)) (n : ℕ) :
    (∫ ω, |∫ x, f x * (φ.sample W ε ω x).re| ^ (2 * n) ∂P) ≤
      (Real.sqrt (2 * n) * ‖ContinuousMap.toLp 2 (volume : Measure UnitTorus) ℝ f‖) ^ (2 * n) := by
  have h := ae_integral_mollified_actual_noise_test W φ hε f
  rw [φ.integral_smul_test_eq_haarMollifiedScalarTest hε f] at h
  rw [integral_congr_ae (h.mono fun ω hω ↦ congrArg (fun r : ℝ ↦ |r| ^ (2 * n)) hω)]
  exact whiteNoise_haarMollified_even_abs_moment_le _ W _ _
    (φ.pairingProfile_nonneg hε) (φ.pairingProfile_mass hε) n

/-- Mollification changes a Lipschitz scalar test by at most its Lipschitz
constant times the physical support radius. -/
theorem UnitTorusMollifier.norm_integral_smul_test_sub_le
    (φ : UnitTorusMollifier) {ε : ℝ} (hε : 0 < ε) (f : C(UnitTorus, ℝ))
    {K : ℝ≥0} (hLip : LipschitzWith K f) :
    ‖(∫ x, f x • φ.test hε x) - ContinuousMap.toLp 2 (volume : Measure UnitTorus) ℝ f‖ ≤
      (K : ℝ) * (ε * φ.radius) := by
  rw [φ.integral_smul_test_eq_haarMollifiedScalarTest hε f]
  let ν : Measure UnitTorus := volume
  letI : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (volume : Measure UnitTorus))
  let κ := φ.pairingProfile hε
  let H := haarMollifiedScalarTest ν κ f (φ.pairingProfile_nonneg hε) (φ.pairingProfile_mass hε)
  let v := ContinuousMap.toLp 2 ν ℝ f
  let B := (K : ℝ) * (ε * φ.radius)
  have hB : 0 ≤ B := mul_nonneg K.coe_nonneg (mul_nonneg hε.le φ.radius_nonneg)
  have hHC : ⇑H =ᵐ[ν] haarMollifiedScalar ν κ f := MemLp.coeFn_toLp _
  have hv : ⇑v =ᵐ[ν] f := ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) ν f
  have hφB (z : UnitTorus) (hz : ε * φ.radius < ‖z‖) : κ z = 0 := by
    change torusRealMollifier 1 (realMollifierDilation4 ε φ.φ) (-z) = 0
    apply φ.periodizedDilation_zero_of_far hε
    simpa only [dist_zero_right, norm_neg] using hz
  change ‖H - v‖ ≤ B
  apply unitTorusLp_norm_le_of_bound hB
  filter_upwards [Lp.coeFn_sub H v, hHC, hv] with x hx h1 h2
  rw [hx, Pi.sub_apply, h1, h2]
  let G (z : UnitTorus) := κ z * (f (x - z) - f x)
  have hG : Continuous G :=
    κ.continuous.mul ((f.continuous.comp (continuous_const.sub continuous_id)).sub continuous_const)
  have hG₁ : Integrable (fun z ↦ κ z * f (x - z)) ν := haarMollifiedScalar_integrable ν κ f x
  have hG₂ : Integrable (fun z ↦ κ z * f x) ν :=
    (κ.continuous.mul continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hGMean : (∫ z, G z ∂ν) = haarMollifiedScalar ν κ f x - f x := by
    simp_rw [G, mul_sub]
    rw [integral_sub hG₁ hG₂, integral_mul_const, φ.pairingProfile_mass hε, one_mul]
    rfl
  rw [← hGMean]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hI : Integrable (fun z ↦ κ z * B) ν :=
    (κ.continuous.mul continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine (integral_mono (hG.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    hI (fun z ↦ ?_)).trans_eq ?_
  · rw [show G z = κ z * (f (x - z) - f x) from rfl, norm_mul,
      Real.norm_of_nonneg (φ.pairingProfile_nonneg hε z)]
    by_cases hz : ‖z‖ ≤ ε * φ.radius
    · apply mul_le_mul_of_nonneg_left _ (φ.pairingProfile_nonneg hε z)
      have h := hLip.dist_le_mul (x - z) x
      rw [dist_eq_norm, dist_eq_norm, sub_sub_cancel_left, norm_neg] at h
      exact h.trans (mul_le_mul_of_nonneg_left hz K.coe_nonneg)
    · change κ z * ‖f (x - z) - f x‖ ≤ κ z * B
      simp [hφB z (lt_of_not_ge hz)]
  · rw [integral_mul_const, φ.pairingProfile_mass hε, one_mul]

/-- Quantitative same-noise L² convergence for the actual mollified sample
under a fixed Lipschitz scalar test. -/
theorem integral_sq_mollified_actual_noise_sub_whiteNoise_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) (φ : UnitTorusMollifier)
    {ε : ℝ} (hε : 0 < ε) (f : C(UnitTorus, ℝ)) {K : ℝ≥0} (hLip : LipschitzWith K f) :
    (∫ ω, ((∫ x, f x * (φ.sample W ε ω x).re) -
      W.evaluate (ContinuousMap.toLp 2 (volume : Measure UnitTorus) ℝ f) ω) ^ 2 ∂P) ≤
        ((K : ℝ) * (ε * φ.radius)) ^ 2 := by
  let a := ∫ x, f x • φ.test hε x
  let v := ContinuousMap.toLp 2 (volume : Measure UnitTorus) ℝ f
  have hlin := W.linearIsometry_coeFn (a - v)
  rw [map_sub] at hlin
  have hPair : (fun ω ↦ (∫ x, f x * (φ.sample W ε ω x).re) - W.evaluate v ω) =ᵐ[P]
      W.evaluate (a - v) := by
    filter_upwards [ae_integral_mollified_actual_noise_test W φ hε f, hlin,
      W.linearIsometry_coeFn a, W.linearIsometry_coeFn v, Lp.coeFn_sub (W.linearIsometry a)
        (W.linearIsometry v)] with ω hSample hLin ha hv hSub
    rw [← hLin, hSub, Pi.sub_apply, ha, hv]
    rw [hSample]
  rw [integral_congr_ae (hPair.mono fun ω hω ↦ congrArg (fun x : ℝ ↦ x ^ 2) hω)]
  have hMom : (∫ ω, W.evaluate (a - v) ω ^ 2 ∂P) = ‖a - v‖ ^ 2 := by
    simpa only [pow_two, real_inner_self_eq_norm_mul_norm] using W.integral_noise_product (a - v) (a - v)
  rw [hMom]
  exact pow_le_pow_left₀ (norm_nonneg _) (φ.norm_integral_smul_test_sub_le hε f hLip) _

/-- Compact support of the mollifier enlarges a localized scalar test
only by its physical radius. -/
theorem UnitTorusMollifier.integral_smul_test_zero_outside_ball
    (φ : UnitTorusMollifier) {ε : ℝ} (hε : 0 < ε) (f : C(UnitTorus, ℝ))
    (z : UnitTorus) (R : ℝ) (hf : ∀ x, x ∉ Metric.closedBall z R → f x = 0) :
    ∀ᵐ y ∂(volume : Measure UnitTorus), y ∉ Metric.closedBall z (R + ε * φ.radius) →
      (∫ x, f x • φ.test hε x : RealTorusL2) y = 0 := by
  rw [φ.integral_smul_test_eq_haarMollifiedScalarTest hε f]
  let ν : Measure UnitTorus := volume
  letI : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (volume : Measure UnitTorus))
  let κ := φ.pairingProfile hε
  let g := haarMollifiedScalarTest ν κ f (φ.pairingProfile_nonneg hε) (φ.pairingProfile_mass hε)
  have hg : ⇑g =ᵐ[ν] haarMollifiedScalar ν κ f := MemLp.coeFn_toLp _
  filter_upwards [hg] with y hy hFar
  rw [hy, haarMollifiedScalar]
  have hZero (u : UnitTorus) : κ u * f (y - u) = 0 := by
    by_cases h : y - u ∈ Metric.closedBall z R
    · have hDist : dist y (y - u) = ‖u‖ := by rw [dist_eq_norm, sub_sub_cancel]
      have hR : dist (y - u) z ≤ R := Metric.mem_closedBall.mp h
      have hTri := dist_triangle y (y - u) z
      rw [hDist] at hTri
      have hu : ε * φ.radius < ‖u‖ := by
        have hN : R + ε * φ.radius < dist y z := lt_of_not_ge (fun h ↦ hFar (Metric.mem_closedBall.mpr h))
        linarith only [hR, hTri, hN]
      have hκ : κ u = 0 := by
        change torusRealMollifier 1 (realMollifierDilation4 ε φ.φ) (-u) = 0
        apply φ.periodizedDilation_zero_of_far hε
        simpa only [dist_zero_right, norm_neg] using hu
      rw [hκ, zero_mul]
    · rw [hf _ h, mul_zero]
  simp_rw [hZero, integral_zero]

/-- Actual mollified observations on disjoint enlarged supported tests
have zero covariance. -/
theorem integral_mollified_actual_noise_product_eq_zero_of_disjoint
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) (φ : UnitTorusMollifier)
    {ε : ℝ} (hε : 0 < ε) (f g : C(UnitTorus, ℝ)) (x y : UnitTorus) (R S : ℝ)
    (hf : ∀ z, z ∉ Metric.closedBall x R → f z = 0)
    (hg : ∀ z, z ∉ Metric.closedBall y S → g z = 0)
    (hDis : Disjoint (Metric.closedBall x (R + ε * φ.radius))
      (Metric.closedBall y (S + ε * φ.radius))) :
    (∫ ω, (∫ z, f z * (φ.sample W ε ω z).re) * (∫ z, g z * (φ.sample W ε ω z).re) ∂P) = 0 := by
  let F : RealTorusL2 := ∫ z, f z • φ.test hε z
  let G : RealTorusL2 := ∫ z, g z • φ.test hε z
  have hPair : (fun ω ↦ (∫ z, f z * (φ.sample W ε ω z).re) *
      (∫ z, g z * (φ.sample W ε ω z).re)) =ᵐ[P] fun ω ↦ W.evaluate F ω * W.evaluate G ω := by
    filter_upwards [ae_integral_mollified_actual_noise_test W φ hε f,
      ae_integral_mollified_actual_noise_test W φ hε g] with ω h₁ h₂
    exact congrArg₂ (· * ·) h₁ h₂
  rw [integral_congr_ae hPair, W.integral_noise_product, MeasureTheory.L2.inner_def]
  have hZero : (fun z ↦ ⟪F z, G z⟫_ℝ) =ᵐ[(volume : Measure UnitTorus)] fun _ ↦ 0 := by
    filter_upwards [φ.integral_smul_test_zero_outside_ball hε f x R hf,
      φ.integral_smul_test_zero_outside_ball hε g y S hg] with z h₁ h₂
    by_cases hz : z ∈ Metric.closedBall x (R + ε * φ.radius)
    · rw [show G z = 0 from h₂ (fun hz' ↦ Set.disjoint_left.mp hDis hz hz'), inner_zero_right]
    · rw [show F z = 0 from h₁ hz, inner_zero_left]
  rw [integral_congr_ae hZero, integral_zero]

/-- Localization errors in the actual mollified noise observation are
controlled by the deterministic L² error of the scalar tests. -/
theorem integral_mollified_actual_noise_difference_even_abs_moment_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) (φ : UnitTorusMollifier)
    {ε : ℝ} (hε : 0 < ε) (f g : C(UnitTorus, ℝ)) (n : ℕ) :
    (∫ ω, |(∫ z, f z * (φ.sample W ε ω z).re) -
      (∫ z, g z * (φ.sample W ε ω z).re)| ^ (2 * n) ∂P) ≤
      (Real.sqrt (2 * n) * ‖ContinuousMap.toLp 2 (volume : Measure UnitTorus) ℝ (f - g)‖) ^ (2 * n) := by
  have hω (ω : Ω) :
      (∫ z, f z * (φ.sample W ε ω z).re) - (∫ z, g z * (φ.sample W ε ω z).re) =
        ∫ z, (f - g) z * (φ.sample W ε ω z).re := by
    have hRe := Complex.continuous_re.comp (φ.sample W ε ω).continuous
    have hF : Integrable (fun z ↦ f z * (φ.sample W ε ω z).re) volume :=
      (f.continuous.mul hRe).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hG : Integrable (fun z ↦ g z * (φ.sample W ε ω z).re) volume :=
      (g.continuous.mul hRe).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    simpa only [ContinuousMap.sub_apply, sub_mul, Pi.sub_apply] using (integral_sub hF hG).symm
  simp_rw [hω]
  exact integral_mollified_actual_noise_even_abs_moment_le W φ hε (f - g) n

/-- Normalization makes the spatial average of the actual microscopic
noise exactly its underlying constant Gaussian coordinate. -/
theorem ae_integral_mollified_actual_noise_eq_constant
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) (φ : UnitTorusMollifier)
    {ε : ℝ} (hε : 0 < ε) : (fun ω ↦ ∫ x, (φ.sample W ε ω x).re) =ᵐ[P]
      W.evaluate (torusConstantNoiseTest 1) := by
  have h := ae_integral_mollified_actual_noise_test W φ hε (1 : C(UnitTorus, ℝ))
  have hTest : (∫ x, (1 : C(UnitTorus, ℝ)) x • φ.test hε x) = torusConstantNoiseTest 1 := by
    rw [φ.integral_smul_test_eq_haarMollifiedScalarTest hε]
    apply Lp.ext
    have hCoe : ⇑(haarMollifiedScalarTest volume (φ.pairingProfile hε) (1 : C(UnitTorus, ℝ))
        (φ.pairingProfile_nonneg hε) (φ.pairingProfile_mass hε)) =ᵐ[(volume : Measure UnitTorus)]
        haarMollifiedScalar volume (φ.pairingProfile hε) 1 := MemLp.coeFn_toLp _
    filter_upwards [hCoe, torusConstantNoiseTest_coe (L := 1)] with x h₁ h₂
    rw [h₁, h₂, haarMollifiedScalar]
    simpa only [ContinuousMap.one_apply, mul_one, inv_one, one_pow] using φ.pairingProfile_mass hε
  rw [hTest] at h
  simpa only [ContinuousMap.one_apply, one_mul] using h

end
end FixedMass
