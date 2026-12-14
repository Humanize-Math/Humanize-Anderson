import PAM4D.Torus
import PAM4D.Volume
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Fourier kernel estimate for bounded torus operators

The Fourier modes below are orthonormal for physical Lebesgue Haar measure
of mass `L⁴`. They give the spatial operator-to-kernel estimate used on
the parabolic inversion line.
-/

open Filter MeasureTheory Set
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Topology

noncomputable section

namespace PAM4D

variable {L : ℝ} [Fact (0 < L)]

abbrev PhysicalTorusL2 (L : ℝ) [Fact (0 < L)] :=
  Lp ℂ 2 (volume : Measure (PAMTorus L))

def torusOperatorModeFn (L : ℝ) [Fact (0 < L)] (k : Grid 4) (x : PAMTorus L) : ℂ :=
  ((L⁻¹ ^ 2 : ℝ) : ℂ) * ∏ j : Fin 4, fourier (k j) (x j)

private theorem torusOperatorModeFn_memLp (k : Grid 4) :
    MemLp (torusOperatorModeFn L k) 2 (volume : Measure (PAMTorus L)) := by
  have hm : Measurable (torusOperatorModeFn L k) :=
    measurable_const.mul (Finset.measurable_prod _ fun j _ ↦
      (fourier (k j)).continuous.measurable.comp (measurable_pi_apply j))
  apply MemLp.of_bound hm.aestronglyMeasurable (L⁻¹ ^ 2)
  filter_upwards with x
  have hnorm (j : Fin 4) : ‖fourier (k j) (x j)‖ = 1 := Circle.norm_coe _
  simp only [torusOperatorModeFn, norm_mul, norm_prod, hnorm, Finset.prod_const_one, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg L⁻¹), le_rfl]

/-- The unit-normalized Fourier mode (L^{-2} e^{2pi i kcdot x/L}). -/
def torusOperatorMode (L : ℝ) [Fact (0 < L)] (k : Grid 4) : PhysicalTorusL2 L :=
  (torusOperatorModeFn_memLp k).toLp (torusOperatorModeFn L k)

theorem torusOperatorMode_coe (k : Grid 4) :
    (⇑(torusOperatorMode L k)) =ᵐ[volume] torusOperatorModeFn L k :=
  MemLp.coeFn_toLp (torusOperatorModeFn_memLp k)

private theorem circle_fourier_inner_integral (i j : ℤ) :
    (∫ x : AddCircle L, conj (fourier i x) * fourier j x) =
      if i = j then (L : ℂ) else 0 := by
  have ho := orthonormal_iff_ite.mp (orthonormal_fourier (T := L)) i j
  rw [ContinuousMap.inner_toLp] at ho
  simp_rw [mul_comm ((fourier j) _) _] at ho
  rw [AddCircle.volume_eq_smul_haarAddCircle, integral_smul_measure, ENNReal.toReal_ofReal (Fact.out : 0 < L).le]
  rw [ho, Complex.real_smul]
  split <;> simp

theorem torusOperatorMode_orthonormal (L : ℝ) [Fact (0 < L)] :
    Orthonormal ℂ (torusOperatorMode L) := by
  classical
  apply orthonormal_iff_ite.mpr
  intro i j
  rw [MeasureTheory.L2.inner_def]
  let F (d : Fin 4) (x : AddCircle L) :=
    conj (fourier (i d) x) * fourier (j d) x
  have he : (∫ x, ⟪torusOperatorMode L i x, torusOperatorMode L j x⟫_ℂ) =
      ((L⁻¹ ^ 2 : ℝ) : ℂ) ^ 2 * ∫ x : PAMTorus L, ∏ d, F d (x d) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [torusOperatorMode_coe (L := L) i, torusOperatorMode_coe (L := L) j] with x hi hj
    rw [hi, hj, RCLike.inner_apply', torusOperatorModeFn, torusOperatorModeFn, map_mul, map_prod]
    simp only [Complex.conj_ofReal, F, Finset.prod_mul_distrib]
    ring
  rw [he, integral_fintype_prod_eq_prod]
  simp_rw [F, circle_fourier_inner_integral]
  by_cases hij : i = j
  · subst j
    simp only [if_pos rfl, if_true, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hL : L ≠ 0 := (Fact.out : 0 < L).ne'
    have hreal : (L⁻¹ ^ (2 : ℕ)) ^ (2 : ℕ) * L ^ (4 : ℕ) = 1 := by
      rw [← pow_mul, show (2 : ℕ) * 2 = 4 by decide, ← mul_pow, inv_mul_cancel₀ hL, one_pow]
    exact_mod_cast hreal
  · obtain ⟨d, hd⟩ := not_forall.mp (fun h : ∀ d : Fin 4, i d = j d ↦ hij (funext h))
    rw [if_neg hij, Finset.prod_eq_zero (Finset.mem_univ d) (if_neg hd), mul_zero]

private def operatorSpatialFrequencySq (L : ℝ) (k : Grid 4) : ℝ :=
  ∑ j : Fin 4, (gridPoint (2 * Real.pi / L) k j) ^ 2

private theorem operatorSpatialFrequencySq_nonneg (L : ℝ) (k : Grid 4) :
    0 ≤ operatorSpatialFrequencySq L k := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private def operatorSpatialWeight (L : ℝ) (k : Grid 4) : ℝ :=
  (1 + operatorSpatialFrequencySq L k) ^ (-5 : ℝ)

/-- Negative Sobolev weight on the two endpoint Fourier modes. -/
def torusOperatorH5Weight (L : ℝ) (k l : Grid 4) : ℝ :=
  (1 + operatorSpatialFrequencySq L k + operatorSpatialFrequencySq L l) ^ (-5 : ℝ)

private theorem torusOperatorH5Weight_nonneg (L : ℝ) (k l : Grid 4) :
    0 ≤ torusOperatorH5Weight L k l := by
  have hk := operatorSpatialFrequencySq_nonneg L k
  have hl := operatorSpatialFrequencySq_nonneg L l
  exact Real.rpow_nonneg (by positivity) _

private theorem torusOperatorH5Weight_le (L : ℝ) (k l : Grid 4) :
    torusOperatorH5Weight L k l ≤ operatorSpatialWeight L l := by
  have hk := operatorSpatialFrequencySq_nonneg L k
  have hl := operatorSpatialFrequencySq_nonneg L l
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)

/-- Matrix coefficient of the actual bounded operator in the normalized
physical Fourier modes. In the unnormalized Fourier transform of a
kernel, the coefficient at `(k,-l)` is this value multiplied by `L⁴`. -/
def torusOperatorKernelCoeff (J : PhysicalTorusL2 L →L[ℂ] PhysicalTorusL2 L) (k l : Grid 4) : ℂ :=
  ⟪torusOperatorMode L k, J (torusOperatorMode L l)⟫_ℂ

private theorem torusOperatorKernelCoeff_bessel (J : PhysicalTorusL2 L →L[ℂ] PhysicalTorusL2 L)
    (l : Grid 4) :
    (∑' k : Grid 4, ENNReal.ofReal (‖torusOperatorKernelCoeff J k l‖ ^ 2)) ≤ ENNReal.ofReal (‖J‖ ^ 2) := by
  have ho := torusOperatorMode_orthonormal L
  let x := J (torusOperatorMode L l)
  have hnorm : ‖x‖ ≤ ‖J‖ := by
    simpa only [x, ho.norm_eq_one l, mul_one] using J.le_opNorm (torusOperatorMode L l)
  have hsum : Summable (fun k : Grid 4 ↦ ‖torusOperatorKernelCoeff J k l‖ ^ 2) :=
    ho.inner_products_summable x
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum]
  exact ENNReal.ofReal_le_ofReal ((ho.tsum_inner_products_le x).trans
    (pow_le_pow_left₀ (norm_nonneg _) hnorm 2))

/-- Bessel's inequality controls the squared (H^{-5}) Fourier-kernel
norm of every bounded physical torus operator, uniformly for (Lge 1). -/
theorem torusOperatorKernel_energy_bound :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ (L : ℝ) [Fact (0 < L)], 1 ≤ L →
      ∀ J : PhysicalTorusL2 L →L[ℂ] PhysicalTorusL2 L,
        (∑' kl : Grid 4 × Grid 4, ENNReal.ofReal
          (torusOperatorH5Weight L kl.1 kl.2 * ‖torusOperatorKernelCoeff J kl.1 kl.2‖ ^ 2)) ≤
            C * ENNReal.ofReal (L ^ 4 * ‖J‖ ^ 2) := by
  obtain ⟨C, hC, hgrid⟩ := normalized_period_lattice (n := 4) (s := 10) (by norm_num)
  refine ⟨C, hC, ?_⟩
  intro L hLpos hL J
  have hL₀ : 0 < L := hLpos.out
  have hsum : ENNReal.ofReal (L⁻¹ ^ (4 : ℕ)) *
      (∑' l : Grid 4, ENNReal.ofReal (operatorSpatialWeight L l)) ≤ C := by
    simpa only [Pi.zero_apply, sub_zero, operatorSpatialWeight, operatorSpatialFrequencySq,
      show (-(10 : ℝ) / 2) = -5 by norm_num] using hgrid L hL (0 : Coordinates 4)
  have hscale : ENNReal.ofReal (L ^ (4 : ℕ)) * ENNReal.ofReal (L⁻¹ ^ (4 : ℕ)) = 1 := by
    rw [← ENNReal.ofReal_mul (pow_nonneg hL₀.le _), ← mul_pow, mul_inv_cancel₀ hL₀.ne', one_pow,
      ENNReal.ofReal_one]
  have hscaled := mul_le_mul_left' hsum (ENNReal.ofReal (L ^ (4 : ℕ)))
  rw [← mul_assoc, hscale, one_mul] at hscaled
  calc
    _ = ∑' l : Grid 4, ∑' k : Grid 4, ENNReal.ofReal
        (torusOperatorH5Weight L k l * ‖torusOperatorKernelCoeff J k l‖ ^ 2) := by
      let f (kl : Grid 4 × Grid 4) : ℝ≥0∞ :=
        ENNReal.ofReal (torusOperatorH5Weight L kl.1 kl.2 * ‖torusOperatorKernelCoeff J kl.1 kl.2‖ ^ 2)
      exact ((Equiv.prodComm (Grid 4) (Grid 4)).tsum_eq f).symm.trans
        (ENNReal.tsum_prod (f := fun l k ↦ f (k, l)))
    _ ≤ ∑' l : Grid 4, ENNReal.ofReal (operatorSpatialWeight L l) *
        ENNReal.ofReal (‖J‖ ^ 2) := by
      apply ENNReal.tsum_le_tsum
      intro l
      calc
        _ ≤ ∑' k : Grid 4, ENNReal.ofReal (operatorSpatialWeight L l) *
            ENNReal.ofReal (‖torusOperatorKernelCoeff J k l‖ ^ 2) := by
          apply ENNReal.tsum_le_tsum
          intro k
          have hw : 0 ≤ operatorSpatialWeight L l :=
            Real.rpow_nonneg (by unfold operatorSpatialFrequencySq; positivity) _
          rw [← ENNReal.ofReal_mul hw]
          exact ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right (torusOperatorH5Weight_le L k l) (sq_nonneg _))
        _ ≤ _ := by
          rw [ENNReal.tsum_mul_left]
          exact mul_le_mul' le_rfl (torusOperatorKernelCoeff_bessel J l)
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_right, ENNReal.ofReal_mul (pow_nonneg hL₀.le _)]
      calc
        _ ≤ (ENNReal.ofReal (L ^ (4 : ℕ)) * C) * ENNReal.ofReal (‖J‖ ^ 2) :=
          mul_le_mul' hscaled le_rfl
        _ = _ := by simp only [mul_assoc, mul_comm, mul_left_comm]

/-- Square-weighted coefficients of the operator's spatial Sobolev kernel.
The physical (L^4) factor in each unnormalized Fourier coefficient
cancels the (L^{-8}) Parseval factor in the squared norm. -/
def torusOperatorH5Coord (J : PhysicalTorusL2 L →L[ℂ] PhysicalTorusL2 L)
    (kl : Grid 4 × Grid 4) : ℂ :=
  (Real.sqrt (torusOperatorH5Weight L kl.1 kl.2) : ℂ) * torusOperatorKernelCoeff J kl.1 kl.2

private theorem torusOperatorH5Coord_sq (J : PhysicalTorusL2 L →L[ℂ] PhysicalTorusL2 L)
    (kl : Grid 4 × Grid 4) :
    ‖torusOperatorH5Coord J kl‖ ^ 2 =
      torusOperatorH5Weight L kl.1 kl.2 * ‖torusOperatorKernelCoeff J kl.1 kl.2‖ ^ 2 := by
  rw [torusOperatorH5Coord, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, Real.sq_sqrt (torusOperatorH5Weight_nonneg _ _ _)]

private theorem torusOperatorH5Coord_memℓp (hL : 1 ≤ L)
    (J : PhysicalTorusL2 L →L[ℂ] PhysicalTorusL2 L) : Memℓp (torusOperatorH5Coord J) 2 := by
  obtain ⟨C, hC, h⟩ := torusOperatorKernel_energy_bound
  have hf : (∑' kl, ENNReal.ofReal (‖torusOperatorH5Coord J kl‖ ^ 2)) < ∞ := by
    simp_rw [torusOperatorH5Coord_sq]
    exact (h L hL J).trans_lt (ENNReal.mul_lt_top hC ENNReal.ofReal_lt_top)
  have hs := ENNReal.summable_toReal hf.ne
  apply memℓp_gen
  simpa only [ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_ofNat, Real.rpow_two] using hs

abbrev TorusOperatorH5 := lp (fun _ : Grid 4 × Grid 4 ↦ ℂ) 2

/-- The spatial (H^{-5}) Fourier realization of a bounded physical torus
operator, with coefficients given by actual matrix elements. -/
def torusOperatorKernelH5 (hL : 1 ≤ L) (J : PhysicalTorusL2 L →L[ℂ] PhysicalTorusL2 L) : TorusOperatorH5 :=
  ⟨torusOperatorH5Coord J, torusOperatorH5Coord_memℓp hL J⟩

theorem torusOperatorKernelH5_apply (hL : 1 ≤ L)
    (J : PhysicalTorusL2 L →L[ℂ] PhysicalTorusL2 L) (kl : Grid 4 × Grid 4) :
    torusOperatorKernelH5 hL J kl = torusOperatorH5Coord J kl := rfl

private theorem torusOperatorKernelH5_energy_eq (hL : 1 ≤ L)
    (J : PhysicalTorusL2 L →L[ℂ] PhysicalTorusL2 L) :
    ENNReal.ofReal (‖torusOperatorKernelH5 hL J‖ ^ 2) =
      ∑' kl : Grid 4 × Grid 4, ENNReal.ofReal
        (torusOperatorH5Weight L kl.1 kl.2 * ‖torusOperatorKernelCoeff J kl.1 kl.2‖ ^ 2) := by
  let F := torusOperatorKernelH5 hL J
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have hs : Summable (fun kl ↦ ‖F kl‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (memℓp_gen_iff hp).mp (lp.memℓp F)
  have hn : ‖F‖ ^ 2 = ∑' kl, ‖F kl‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using lp.norm_rpow_eq_tsum hp F
  rw [show torusOperatorKernelH5 hL J = F from rfl, hn,
    ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hs]
  exact tsum_congr fun kl ↦ congrArg ENNReal.ofReal (torusOperatorH5Coord_sq J kl)

/-- The norm version of the operator-to-kernel inequality, with a constant
independent of the period (Lge 1). -/
theorem torusOperatorKernelH5_norm_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℝ) [Fact (0 < L)] (hL : 1 ≤ L)
      (J : PhysicalTorusL2 L →L[ℂ] PhysicalTorusL2 L),
      ‖torusOperatorKernelH5 hL J‖ ≤ C * L ^ 2 * ‖J‖ := by
  obtain ⟨C, hC, h⟩ := torusOperatorKernel_energy_bound
  refine ⟨Real.sqrt C.toReal, Real.sqrt_nonneg _, ?_⟩
  intro L hL₀ hL J
  have henergy := h L hL J
  rw [← torusOperatorKernelH5_energy_eq hL J] at henergy
  have hsq := ENNReal.toReal_mono (ENNReal.mul_lt_top hC ENNReal.ofReal_lt_top).ne henergy
  rw [ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hsq
  rw [← Real.sqrt_sq (norm_nonneg _)]
  refine (Real.sqrt_le_sqrt hsq).trans_eq ?_
  rw [Real.sqrt_mul ENNReal.toReal_nonneg, show L ^ 4 = (L ^ 2) ^ 2 by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), mul_assoc]

/-- The kernel construction is linear in the bounded operator. -/
def torusOperatorKernelH5Linear (hL : 1 ≤ L) :
    (PhysicalTorusL2 L →L[ℂ] PhysicalTorusL2 L) →ₗ[ℂ] TorusOperatorH5 where
  toFun := torusOperatorKernelH5 hL
  map_add' J K := by
    ext kl
    simp only [lp.coeFn_add, Pi.add_apply, torusOperatorKernelH5_apply, torusOperatorH5Coord,
      torusOperatorKernelCoeff, ContinuousLinearMap.add_apply, inner_add_right, mul_add]
  map_smul' c J := by
    ext kl
    simp only [lp.coeFn_smul, Pi.smul_apply, torusOperatorKernelH5_apply, torusOperatorH5Coord,
      torusOperatorKernelCoeff, ContinuousLinearMap.smul_apply, inner_smul_right,
      RingHom.id_apply, smul_eq_mul]
    rw [mul_left_comm]

/-- Continuity of the Fourier-kernel map permits passage from
operator-valued measurable frequency families to Sobolev-valued ones. -/
theorem continuous_torusOperatorKernelH5 (hL : 1 ≤ L) :
    Continuous (torusOperatorKernelH5 hL) := by
  obtain ⟨C, hC, h⟩ := torusOperatorKernelH5_norm_le
  exact ((torusOperatorKernelH5Linear hL).mkContinuous (C * L ^ 2) (h L hL)).continuous

/-- Resolvent residual comparison after applying the physical torus
operator-to-kernel map. The hypotheses are the domain identity and its
left inverse, so the estimate also applies to an unbounded generator. -/
theorem torusOperatorKernelH5_resolvent_sub_parametrix :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℝ) [Fact (0 < L)] (hL : 1 ≤ L)
      {D : Submodule ℂ (PhysicalTorusL2 L)}
      (A : D →ₗ[ℂ] PhysicalTorusL2 L) (Pdomain : PhysicalTorusL2 L →ₗ[ℂ] D)
      (R P T : PhysicalTorusL2 L →L[ℂ] PhysicalTorusL2 L)
      (_ : ∀ f, P f = (Pdomain f : PhysicalTorusL2 L))
      (_ : ∀ u : D, R (A u) = (u : PhysicalTorusL2 L))
      (_ : ∀ f, A (Pdomain f) = f + T f),
      ‖torusOperatorKernelH5 hL (R - P)‖ ≤ C * L ^ 2 * ‖R‖ * ‖T‖ := by
  obtain ⟨C, hC, h⟩ := torusOperatorKernelH5_norm_le
  refine ⟨C, hC, ?_⟩
  intro L hL₀ hL D A Pdomain R P T hP hleft hresidual
  refine (h L hL (R - P)).trans ?_
  simpa only [mul_assoc] using
    mul_le_mul_of_nonneg_left (norm_resolvent_sub_parametrix A Pdomain R P T hP hleft hresidual)
      (mul_nonneg hC (sq_nonneg L))

end PAM4D
