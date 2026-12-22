import Critical.CommonKernel

/-!
§1.3. Reciprocal tuning and the full positive-cutoff filter. The extension
away from small cutoffs keeps a strictly positive coupling even when the
denominator in the displayed formula is nonpositive.
-/

noncomputable section
open PAM4D FixedMass MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal FixedMass
namespace Critical
namespace Cutoff

private theorem critical_pos : 0 < lambdaCritical :=
  mul_pos (Real.sqrt_pos.mpr (by norm_num)) Real.pi_pos

def exactStrength (u ε : ℝ) : ℝ :=
  if 0 < logCutoff ε + 21/32 * Real.log (logCutoff ε) + u
    then tuned u (logCutoff ε)
    else lambdaCritical

theorem exactStrength_pos (u : ℝ) {ε : ℝ} (h : 0 < ε ∧ ε < 1) :
    0 < exactStrength u ε := by
  have hp : 0 < logCutoff ε :=
    Real.log_pos ((lt_div_iff₀ h.1).mpr (by simpa using h.2))
  unfold exactStrength
  split
  · next hy => exact mul_pos critical_pos (Real.sqrt_pos.mpr (div_pos hp hy))
  · exact critical_pos

/-- Preserve the specified ε on the entire punctured unit interval. -/
def exactCutoff (u ε : ℝ) : Cutoff :=
  if h : 0 < ε ∧ ε < 1 then
    ⟨ε, exactStrength u ε, h.1, h.2, exactStrength_pos u h⟩
  else
    ⟨1/2, lambdaCritical, by norm_num, by norm_num, critical_pos⟩

theorem exactCutoff_spec (u : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (exactCutoff u ε).ε = ε ∧
      (exactCutoff u ε).strength = tuned u (logCutoff ε) ∧
      error u (exactCutoff u ε) = 0 := by
  have hL : Tendsto logCutoff (𝓝[>] 0) atTop := by
    change Tendsto (fun ε : ℝ => Real.log (1 / ε)) (𝓝[>] 0) atTop
    simpa only [one_div, Function.comp_def] using
      Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  have he : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < 1 :=
    (gt_mem_nhds zero_lt_one : ∀ᶠ ε : ℝ in 𝓝 0, ε < 1).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, he, hL.eventually (eventually_ge_atTop 1),
    hL.eventually (eventually_gt_atTop (-u))] with ε hε hε' h1 h2
  have h : 0 < ε ∧ ε < 1 := ⟨hε,hε'⟩
  have hp : 0 < logCutoff ε := zero_lt_one.trans_le h1
  have hy : 0 < logCutoff ε + 21/32 * Real.log (logCutoff ε) + u := by
    linarith [Real.log_nonneg h1]
  have hs : (exactCutoff u ε).strength = tuned u (logCutoff ε) := by
    simp only [exactCutoff, dif_pos h, exactStrength, if_pos hy]
  have hεe : (exactCutoff u ε).ε = ε := by simp only [exactCutoff, dif_pos h]
  refine ⟨hεe, hs, ?_⟩
  unfold error y length
  rw [hεe, hs, tuned_sq hp hy]
  have hπ := Real.pi_pos
  field_simp
  ring

theorem exactCutoff_tendsto (u : ℝ) :
    Tendsto (exactCutoff u) (𝓝[>] 0) (approach u) := by
  refine tendsto_iff.mpr ⟨?_, ?_⟩
  · exact (tendsto_id.mono_right nhdsWithin_le_nhds).congr'
      ((exactCutoff_spec u).mono fun _ h => h.1.symm)
  · exact tendsto_const_nhds.congr' ((exactCutoff_spec u).mono fun _ h => h.2.2.symm)

theorem exact_zero :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, (exactCutoff 0 ε).ε = ε ∧
      (exactCutoff 0 ε).strength = Real.sqrt 2 * Real.pi *
        Real.sqrt (logCutoff ε / (logCutoff ε + 21/32 * Real.log (logCutoff ε))) := by
  filter_upwards [exactCutoff_spec 0] with ε h
  exact ⟨h.1, by simpa only [tuned, lambdaCritical, add_zero] using h.2.1⟩

private def ratio (i : Cutoff) := i.strength / lambdaCritical

private theorem ratio_pos (i : Cutoff) : 0 < ratio i := div_pos i.coupling_pos critical_pos

private theorem ratio_identity (i : Cutoff) : i.y * ratio i ^ 2 = i.length := by
  rw [ratio, div_pow, lambdaCritical_sq, y]
  have h := i.coupling_pos
  have hp := Real.pi_pos
  field_simp

private def drift (u : ℝ) (i : Cutoff) := 21/32 * Real.log i.length + u

/-- Remainder after multiplying the relative coupling error by L. -/
def lambdaError (u : ℝ) (i : Cutoff) :=
  i.length * (i.strength / lambdaCritical -
    (1 - 21/64 * (Real.log i.length / i.length) - u / (2 * i.length)))

private theorem lambdaError_eq (u : ℝ) (i : Cutoff) :
    lambdaError u i = i.length * (ratio i - 1) + drift u i / 2 := by
  unfold lambdaError drift ratio
  have h := i.length_pos
  field_simp
  ring

private theorem error_eq (u : ℝ) (i : Cutoff) :
    error u i = i.y - i.length - drift u i := by
  unfold error drift
  ring

/-- The two linearizations differ by an explicit quadratic remainder. -/
private theorem correction (u : ℝ) (i : Cutoff) :
    error u i + 2 * lambdaError u i =
      (Real.sqrt i.length * (ratio i - 1)) ^ 2 * (2 * ratio i + 1) / ratio i ^ 2 := by
  rw [lambdaError_eq, error_eq, mul_pow, Real.sq_sqrt i.length_pos.le,
    eq_div_iff (pow_ne_zero 2 (ratio_pos i).ne')]
  linear_combination ratio_identity i

private theorem sqrt_top {J : Type*} {l : Filter J} {i : J → Cutoff}
    (hL : Tendsto (fun j => (i j).length) l atTop) :
    Tendsto (fun j => Real.sqrt (i j).length) l atTop := by
  simp_rw [Real.sqrt_eq_rpow]
  exact (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hL

private theorem drift_small {J : Type*} {l : Filter J} {i : J → Cutoff}
    (u : ℝ) (hL : Tendsto (fun j => (i j).length) l atTop) :
    Tendsto (fun j => drift u (i j) / Real.sqrt (i j).length) l (𝓝 0) := by
  have hlog : Tendsto (fun j => Real.log (i j).length / Real.sqrt (i j).length) l (𝓝 0) := by
    simp_rw [Real.sqrt_eq_rpow]
    exact (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero.comp hL
  have hu := (tendsto_const_nhds (x := u)).div_atTop (sqrt_top hL)
  simpa only [drift, add_div, mul_div_assoc, mul_zero, add_zero] using
    (hlog.const_mul (21/32:ℝ)).add hu

private theorem correction_small {J : Type*} {l : Filter J} {i : J → Cutoff}
    (u : ℝ) (hL : Tendsto (fun j => (i j).length) l atTop)
    (hs : Tendsto (fun j => Real.sqrt (i j).length * (ratio (i j) - 1)) l (𝓝 0)) :
    Tendsto (fun j => error u (i j) + 2 * lambdaError u (i j)) l (𝓝 0) := by
  have hr : Tendsto (fun j => ratio (i j)) l (𝓝 1) := by
    have hh := (hs.div_atTop (sqrt_top hL)).add_const 1
    rw [zero_add] at hh
    refine hh.congr' (.of_forall fun j => ?_)
    have hp := Real.sqrt_pos.mpr (i j).length_pos
    field_simp
  simp_rw [correction]
  simpa using ((hs.pow 2).mul ((hr.const_mul 2).add_const 1)).div
    (hr.pow 2) (by norm_num)

/-- Formula (lambdaform), for arbitrary nets of positive couplings.
The error on the right is normalized by L, so its convergence to zero
is precisely the stated little-o(1/L) expansion. -/
theorem lambdaform {J : Type*} {l : Filter J} {i : J → Cutoff}
    (u : ℝ) (hL : Tendsto (fun j => (i j).length) l atTop) :
    Tendsto (fun j => error u (i j)) l (𝓝 0) ↔
      Tendsto (fun j => lambdaError u (i j)) l (𝓝 0) := by
  have hd := drift_small u hL
  have hroot := sqrt_top hL
  constructor
  · intro he
    have hdiff : Tendsto (fun j => ((i j).y - (i j).length) / Real.sqrt (i j).length) l (𝓝 0) := by
      have hh := (he.div_atTop hroot).add hd
      rw [zero_add] at hh
      refine hh.congr' (.of_forall fun j => ?_)
      rw [← add_div, error_eq, sub_add_cancel]
    have hq : Tendsto (fun j => (i j).y / (i j).length) l (𝓝 1) := by
      have hh := (hdiff.div_atTop hroot).add_const 1
      rw [zero_add] at hh
      refine hh.congr' (.of_forall fun j => ?_)
      rw [div_div, ← sq, Real.sq_sqrt (i j).length_pos.le]
      have hp := (i j).length_pos
      field_simp
    have hr : Tendsto (fun j => ratio (i j)) l (𝓝 1) := by
      have hh := (hq.inv₀ (by norm_num)).sqrt
      rw [inv_one, Real.sqrt_one] at hh
      refine hh.congr' (.of_forall fun j => ?_)
      have hy : 0 < (i j).y := by
        have hp := (i j).length_pos
        have hs := (i j).coupling_pos
        unfold y
        positivity
      rw [inv_div, show (i j).length / (i j).y = ratio (i j) ^ 2 from
        (div_eq_iff hy.ne').mpr (by rw [mul_comm, ratio_identity]),
        Real.sqrt_sq (ratio_pos _).le]
    have hs : Tendsto (fun j => Real.sqrt (i j).length * (ratio (i j) - 1)) l (𝓝 0) := by
      have hh := ((hr.pow 2).mul hdiff).neg.div (hr.add_const 1) (by norm_num)
      rw [mul_zero, neg_zero, zero_div] at hh
      refine hh.congr' (.of_forall fun j => ?_)
      have hrp := ratio_pos (i j)
      have hp := Real.sqrt_pos.mpr (i j).length_pos
      field_simp
      linear_combination -ratio_identity (i j) +
        (1 - ratio (i j) ^ 2) * Real.sq_sqrt (i j).length_pos.le
    have hh := ((correction_small u hL hs).sub he).div_const 2
    rw [sub_zero, zero_div] at hh
    refine hh.congr' (.of_forall fun j => ?_)
    ring
  · intro hb
    have hs : Tendsto (fun j => Real.sqrt (i j).length * (ratio (i j) - 1)) l (𝓝 0) := by
      have hh := (hb.div_atTop hroot).sub (hd.div_const 2)
      rw [zero_div, sub_zero] at hh
      refine hh.congr' (.of_forall fun j => ?_)
      rw [lambdaError_eq, add_div, div_right_comm (drift u (i j)), add_sub_cancel_right]
      have hp := Real.sqrt_pos.mpr (i j).length_pos
      rw [div_eq_iff hp.ne', mul_right_comm, ← sq, Real.sq_sqrt (i j).length_pos.le]
    have hh := (correction_small u hL hs).sub (hb.const_mul 2)
    simpa only [mul_zero, sub_zero, add_sub_cancel_right] using hh


/-- A constant critical coupling misses every fixed-u window, because
the logarithmic correction diverges. -/
theorem constant_outside {J : Type*} {l : Filter J} [l.NeBot] {i : J → Cutoff}
    (u : ℝ) (hc : ∀ᶠ j in l, (i j).strength = lambdaCritical) :
    ¬ Tendsto i l (approach u) := by
  intro hi
  have he := (tendsto_iff.mp hi).2
  have ht := Real.tendsto_log_atTop.comp (length_tendsto.comp hi)
  obtain ⟨j,hj,hlog,herr⟩ :=
    (hc.and ((ht.eventually (eventually_gt_atTop ((1-u)*32/21))).and
      (he.eventually (lt_mem_nhds (by norm_num : (-1:ℝ) < 0))))).exists
  have hy : (i j).y = (i j).length := by
    have hr : ratio (i j) = 1 := by rw [ratio, hj, div_self critical_pos.ne']
    simpa only [hr, one_pow, mul_one] using ratio_identity (i j)
  change (1-u)*32/21 < Real.log (i j).length at hlog
  change -1 < error u (i j) at herr
  rw [error, hy] at herr
  linarith


end Cutoff

open Cutoff
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {φ : UnitTorusMollifier} {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}

def centeredCutoff (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (ε : ℝ) :=
  (exactCutoff 0 ε, referenceMass φ W (exactCutoff 0 ε))

theorem centeredCutoff_tendsto :
    Tendsto (centeredCutoff φ W) (𝓝[>] 0) (window φ W 0 (𝓝 0)) := by
  refine (window_spec φ W).mpr ⟨exactCutoff_tendsto 0, ?_⟩
  simp only [centeredCutoff, displacement, sub_self, mul_zero]
  exact tendsto_const_nhds

set_option maxHeartbeats 600000 in
/-- Existence in Conjecture II, on the full filter ε ↓ 0. The law is
expressed in the Fourier representation of H⁻¹⁶, with compatible lifts in
every H⁻ᵗ and a non-Gaussian smooth quadratic witness. -/
theorem Theorem11.corollary (h : Theorem11 φ W 0) :
    ∃ μ : Law,
      Tendsto (actual φ W ∘ centeredCutoff φ W) (𝓝[>] 0) (𝓝 μ) ∧
      QuadraticNonGaussian μ ∧ (∀ x, (μ : Measure Fourier) ≠ Measure.dirac x) ∧
      (∀ᵐ x ∂(μ : Measure Fourier), ∀ t : ℝ, 0 < t → HasOrder t x) ∧
      ∀ (t : ℝ) (ht : 0 < t), ∃ μt : Law,
        Tendsto ((physicalRealization φ W ht).law ∘ centeredCutoff φ W) (𝓝[>] 0) (𝓝 μt) ∧
        ((∃ h : t ≤ 16, weaken (sub_nonneg.mpr h) μt = μ) ∨
         (∃ h : 16 ≤ t, μt = weaken (sub_nonneg.mpr h) μ)) := by
  obtain ⟨ν,hν,hdir,hord,hfull⟩ := h.common
  have hc := centeredCutoff_tendsto (φ := φ) (W := W)
  refine ⟨ν 0, (hν.weak 0).comp hc, hν.nonGaussian 0, hdir 0,
    hord 0, ?_⟩
  intro t ht
  obtain ⟨μt,hh,hcompat⟩ := hfull t ht 0
  exact ⟨μt,hh.comp hc,hcompat⟩

namespace KernelDistribution

open scoped InnerProductSpace ComplexConjugate

/-- Two real coordinates for each complex Fourier coefficient.
The weight is 1 + |2πk|² + |2πl|² for both coordinates. -/
def weight : Mode ⊕ Mode → ℝ := Sum.elim energy energy

abbrev Space := FourierDistribution weight
abbrev Probe := FourierDistribution.RapidTest weight

def coeff (x : Fourier) : Mode ⊕ Mode → ℝ :=
  Sum.elim (fun k => (raw x k).re) (fun k => (raw x k).im)

theorem coeff_continuous : Continuous coeff := by
  apply continuous_pi
  rintro (k | k)
  · exact Complex.continuous_re.comp (raw_continuous k)
  · exact Complex.continuous_im.comp (raw_continuous k)

theorem raw_bound (x : Fourier) (k : Mode) : ‖raw x k‖ ≤ ‖x‖ * energy k ^ 8 := by
  have hp := zero_lt_one.trans_le (energy_ge k)
  have he : (factor 16 k)⁻¹ = energy k ^ 8 := by
    rw [factor, Real.sqrt_eq_rpow, ← Real.rpow_mul hp.le,
      show (-16:ℝ) * (1/2) = -((8:ℕ):ℝ) by norm_num,
      Real.rpow_neg hp.le, inv_inv, Real.rpow_natCast]
  rw [raw, norm_div, Complex.norm_real, Real.norm_of_nonneg (factor_pos _ _).le,
    div_eq_mul_inv, he]
  exact mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm (by norm_num) x k) (by positivity)

theorem in_box {x : Fourier} {N : ℕ} (h : ‖x‖ < (N:ℝ)) :
    coeff x ∈ distributionCoefficientBox weight (8,N) := by
  have hbound (k : Mode) : ‖raw x k‖ ≤ (N:ℝ) * energy k ^ 8 :=
    (raw_bound x k).trans (mul_le_mul_of_nonneg_right h.le (by positivity))
  rintro (k | k) _
  · exact abs_le.mp ((Complex.abs_re_le_norm _).trans (hbound k))
  · exact abs_le.mp ((Complex.abs_im_le_norm _).trans (hbound k))

/-- Continuous inclusion H⁻¹⁶ → distributions with the polynomial
coefficient box topology of the fixed-mass development. -/
def include16 (x : Fourier) : Space :=
  ⟨coeff x, by
    obtain ⟨N,hN⟩ := exists_nat_gt ‖x‖
    exact ⟨(8,N),in_box hN⟩⟩

theorem include16_continuous : Continuous include16 := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨N,hN⟩ := exists_nat_gt ‖x‖
  let s : Set Fourier := {y | ‖y‖ < (N:ℝ)}
  have hs : s ∈ 𝓝 x := continuous_norm.continuousAt.eventually (gt_mem_nhds hN)
  suffices ContinuousOn include16 s from this.continuousAt hs
  rw [continuousOn_iff_continuous_restrict]
  let b : s → distributionCoefficientBox weight (8,N) :=
    fun y => ⟨coeff y.val, in_box y.property⟩
  have hb : Continuous b :=
    (coeff_continuous.comp continuous_subtype_val).subtype_mk _
  exact (FourierDistribution.continuous_ofBox _).comp hb

theorem include16_injective : Function.Injective include16 := by
  intro x y he
  ext k
  have h : raw x k = raw y k := Complex.ext
    (congrArg (fun z : Space => z.coeff (.inl k)) he)
    (congrArg (fun z : Space => z.coeff (.inr k)) he)
  have hp := Complex.ofReal_ne_zero.mpr (factor_pos 16 k).ne'
  unfold raw at h
  exact mul_right_cancel₀ (inv_ne_zero hp) (by simpa only [div_eq_mul_inv] using h)

private def tensor (f : UnitTorusL2) (k : Mode) :=
  conj ((torusOperatorFourierBasis 1).repr f k.1) * (torusOperatorFourierBasis 1).repr f k.2

private theorem tensor_summable {f : UnitTorusL2} (hf : SmoothReal f) (n : ℕ) :
    Summable fun k : Mode => energy k ^ n * ‖tensor f k‖ := by
  have hfreq (k : Grid 4) : 0 ≤ frequency k := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hn (k : Grid 4) : 0 ≤ (1 + frequency k) ^ n *
      ‖(torusOperatorFourierBasis 1).repr f k‖ :=
    mul_nonneg (pow_nonneg (by linarith [hfreq k]) _) (norm_nonneg _)
  have hs := (hf.2 n).mul_of_nonneg (hf.2 n) hn hn
  refine hs.of_nonneg_of_le (fun k => mul_nonneg (pow_nonneg
    (zero_le_one.trans (energy_ge k)) _) (norm_nonneg _)) (fun k => ?_)
  rw [tensor,norm_mul,Complex.norm_conj,mul_mul_mul_comm
    ((1 + frequency k.1) ^ n), ← mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (zero_le_one.trans (energy_ge k)) (by
      unfold energy
      nlinarith only [mul_nonneg (hfreq k.1) (hfreq k.2)]) n) (by positivity)

/-- The real pairing with the smooth quadratic test f ⊗ f, expressed
in the convention for the operator matrix entries ⟨eₖ,Reₗ⟩. -/
def quadratic {f : UnitTorusL2} (hf : SmoothReal f) : Probe :=
  ⟨Sum.elim (fun k => (tensor f k).re) (fun k => -(tensor f k).im), by
    intro n
    have hn (k : Mode) : 0 ≤ energy k ^ n := pow_nonneg (zero_le_one.trans (energy_ge k)) _
    apply Summable.sum
    · exact (tensor_summable hf n).of_nonneg_of_le
        (fun k => mul_nonneg (hn k) (abs_nonneg _))
        (fun k => mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (hn k))
    · refine (tensor_summable hf n).of_nonneg_of_le
        (fun k => mul_nonneg (hn k) (abs_nonneg _)) (fun k => ?_)
      change energy k ^ n * |-(tensor f k).im| ≤ _
      rw [abs_neg]
      exact mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) (hn k)⟩

private def unitEntry (k : Mode) (z : ℂ) : UnitTorusOperator :=
  (innerSL ℂ (torusOperatorMode 1 k.2)).smulRight (z • torusOperatorMode 1 k.1)

private theorem unitEntry_kernel (x : Fourier) (k : Mode) :
    kernel16 (unitEntry k (raw x k)) = lp.single 2 k (x k) := by
  ext j
  have h := orthonormal_iff_ite.mp (torusOperatorMode_orthonormal 1)
  rw [kernel16_apply, torusOperatorKernelCoeff, unitEntry, ContinuousLinearMap.smulRight_apply,
    innerSL_apply, inner_smul_right, inner_smul_right, h, h]
  by_cases hj : j = k
  · subst j
    rw [lp.single_apply_self, if_pos rfl, if_pos rfl, mul_one, one_mul, raw,
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (factor_pos _ _).ne')]
  rw [lp.single_apply_ne _ _ _ hj]
  by_cases hr : k.2 = j.2
  · have hl : j.1 ≠ k.1 := fun hh => hj (Prod.ext hh hr.symm)
    rw [if_neg hl, mul_zero, mul_zero, mul_zero]
  · rw [if_neg hr, zero_mul, mul_zero]

private theorem unitEntry_form (f : UnitTorusL2) (k : Mode) (z : ℂ) :
    ⟪f, unitEntry k z f⟫_ℂ = z * tensor f k := by
  rw [unitEntry, ContinuousLinearMap.smulRight_apply, innerSL_apply, inner_smul_right,
    inner_smul_right, tensor, HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply,
    torusOperatorFourierBasis_apply, torusOperatorFourierBasis_apply, inner_conj_symm]
  ring

/-- Smooth quadratic evaluation extends from operators to all H⁻¹⁶
kernels. The agreement on single entries and their ℓ² expansion are
sufficient, without assumptions on the support of the limiting law. -/
theorem quadratic_eq {f : UnitTorusL2} (hf : SmoothReal f) (L : Fourier →L[ℝ] ℝ)
    (hL : ∀ R : UnitTorusOperator, L (kernel16 R) = (⟪f, R f⟫_ℂ).re) (x : Fourier) :
    (include16 x).pair (quadratic hf) = L x := by
  let g (j : Mode ⊕ Mode) := (include16 x).coeff j * (quadratic hf).val j
  have hg : Summable g := (include16 x).pair_summable (quadratic hf)
  have hl := hg.comp_injective Sum.inl_injective
  have hr := hg.comp_injective Sum.inr_injective
  change (∑' j, g j) = L x
  rw [Summable.tsum_sum hl hr]
  refine (hl.tsum_add hr).symm.trans ?_
  have hs := (lp.hasSum_single (by norm_num : (2:ℝ≥0∞) ≠ ⊤) x).mapL L
  refine (tsum_congr fun k => ?_).trans hs.tsum_eq
  change (raw x k).re * (tensor f k).re + (raw x k).im * -(tensor f k).im =
    L (lp.single 2 k (x k))
  rw [← unitEntry_kernel, hL, unitEntry_form, Complex.mul_re]
  ring

def push (μ : Law) : ProbabilityMeasure Space :=
  μ.map include16_continuous.measurable.aemeasurable

theorem push_continuous : Continuous push :=
  ProbabilityMeasure.continuous_map include16_continuous

open scoped NNReal

def NonGaussian (μ : ProbabilityMeasure Space) : Prop :=
  ∃ (f : UnitTorusL2) (hf : SmoothReal f),
    ∀ (m : ℝ) (v : ℝ≥0), (μ : Measure Space).map (fun d => d.pair (quadratic hf)) ≠
      gaussianReal m v

theorem push_nonGaussian {μ : Law} (h : QuadraticNonGaussian μ) :
    NonGaussian (push μ) := by
  obtain ⟨f,L,hf,hL,hne⟩ := h
  refine ⟨f,hf,fun m v => ?_⟩
  rw [push, ProbabilityMeasure.toMeasure_map,
    Measure.map_map (FourierDistribution.continuous_pair _).measurable
      include16_continuous.measurable]
  have he : (fun d : Space => d.pair (quadratic hf)) ∘ include16 = L :=
    funext (quadratic_eq hf L hL)
  rw [he]
  exact hne _ _

theorem nonconstant {μ : ProbabilityMeasure Space} (h : NonGaussian μ) (d : Space) :
    (μ : Measure Space) ≠ Measure.dirac d := by
  obtain ⟨f,hf,hne⟩ := h
  intro he
  apply hne (d.pair (quadratic hf)) 0
  rw [he, Measure.map_dirac (FourierDistribution.continuous_pair _).measurable,
    gaussianReal_zero_var]


end KernelDistribution


/-- Corollary (existence) in Fourier distributions on the product torus.
The pushforward uses the full inverse at mass c° and the exact coupling
of `Cutoff.exact_zero`. No subsequence is selected. -/
theorem Theorem11.distribution_corollary (h : Theorem11 φ W 0) :
    ∃ μ : ProbabilityMeasure KernelDistribution.Space,
      Tendsto (KernelDistribution.push ∘ actual φ W ∘ centeredCutoff φ W) (𝓝[>] 0) (𝓝 μ) ∧
      KernelDistribution.NonGaussian μ ∧
      ∀ d, (μ : Measure KernelDistribution.Space) ≠ Measure.dirac d := by
  obtain ⟨ν,hν,hng,_⟩ := h.corollary
  have hn := KernelDistribution.push_nonGaussian hng
  exact ⟨KernelDistribution.push ν, (KernelDistribution.push_continuous.tendsto ν).comp hν,
    hn, KernelDistribution.nonconstant hn⟩


end Critical
