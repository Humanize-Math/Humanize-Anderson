import FixedMass.DistributionTorus
import FixedMass.QuadraticTightnessBoxes
import FixedMass.QuadraticTightnessCharacteristic
import Mathlib.Logic.Denumerable
import PAM4D.Gaussian

/-!
# Tightness of the symmetric Fourier kernel laws

The pairing on rapid coefficient tests is the actual bilinear pairing of a
Fourier distribution with the tensor product of its tests. The Baire-space
argument applies directly to these pairings.
-/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal Topology

namespace FixedMass

noncomputable section

variable {J : Type*} {weight : J → ℝ}

private abbrev productWeight (weight : J → ℝ) :=
  fun p : J × J ↦ weight p.1 * weight p.2

private theorem weightedCoefficient_abs {w : RapidCoefficientSpace weight} (hw : ∀ j, 1 ≤ weight j)
    (n : ℕ) (j : J) : |w.1 n j| = weight j ^ n * |w.1 0 j| := by
  have h := w.2 n j
  rw [h, abs_mul, abs_of_nonneg (pow_nonneg (zero_le_one.trans (hw j)) _)]

/-- Tensor of two rapid sequences, viewed as a rapid test on the product. -/
def rapidCoefficientTensor (hw : ∀ j, 1 ≤ weight j) (f g : RapidCoefficientSpace weight) :
    FourierDistribution.RapidTest (productWeight weight) := by
  refine ⟨fun p ↦ f.1 0 p.1 * g.1 0 p.2, fun n ↦ ?_⟩
  have hF := (rapidCoefficient_norm_hasSum f n).summable
  have hG := (rapidCoefficient_norm_hasSum g n).summable
  refine (hF.mul_of_nonneg hG (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).congr ?_
  intro p
  rw [Real.norm_eq_abs, Real.norm_eq_abs, weightedCoefficient_abs hw n p.1,
    weightedCoefficient_abs hw n p.2, abs_mul]
  simp only [productWeight, mul_pow]
  ring

private theorem kernel_tensor_norm_le (hw : ∀ j, 1 ≤ weight j)
    (a : FourierDistribution (productWeight weight)) {n M : ℕ}
    (ha : a.coeff ∈ distributionCoefficientBox (productWeight weight) (n, M))
    (f g : RapidCoefficientSpace weight) :
    ‖a.pair (rapidCoefficientTensor hw f g)‖ ≤
      (M : ℝ) * rapidCoefficientSeminorm weight n f * rapidCoefficientSeminorm weight n g := by
  let F (i : J) := ‖f.1 n i‖
  let G (j : J) := ‖g.1 n j‖
  let H (p : J × J) := a.coeff p * (f.1 0 p.1 * g.1 0 p.2)
  let D (p : J × J) := (M : ℝ) * (F p.1 * G p.2)
  have hF : Summable F := (rapidCoefficient_norm_hasSum f n).summable
  have hG : Summable G := (rapidCoefficient_norm_hasSum g n).summable
  have hProd : Summable fun p : J × J ↦ F p.1 * G p.2 :=
    hF.mul_of_nonneg hG (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  have hBound (p : J × J) : ‖H p‖ ≤ D p := by
    change ‖a.coeff p * (f.1 0 p.1 * g.1 0 p.2)‖ ≤
      (M : ℝ) * (‖f.1 n p.1‖ * ‖g.1 n p.2‖)
    rw [norm_mul, norm_mul, Real.norm_eq_abs (a.coeff p), Real.norm_eq_abs (f.1 0 p.1),
      Real.norm_eq_abs (g.1 0 p.2), Real.norm_eq_abs (f.1 n p.1), Real.norm_eq_abs (g.1 n p.2),
      weightedCoefficient_abs (w := f) hw n p.1, weightedCoefficient_abs (w := g) hw n p.2]
    have hac : |a.coeff p| ≤ (M : ℝ) * productWeight weight p ^ n :=
      abs_le.mpr (ha p (mem_univ p))
    calc
      _ ≤ ((M : ℝ) * productWeight weight p ^ n) * (|f.1 0 p.1| * |g.1 0 p.2|) :=
        mul_le_mul_of_nonneg_right hac (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = _ := by simp only [productWeight, mul_pow]; ring
  have hD : Summable D := hProd.mul_left (M : ℝ)
  have hSumm : Summable (fun p ↦ ‖H p‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hBound hD
  change ‖∑' p, H p‖ ≤ _
  calc
    _ ≤ ∑' p, ‖H p‖ := norm_tsum_le_tsum_norm hSumm
    _ ≤ ∑' p, D p := hSumm.tsum_le_tsum hBound hD
    _ = _ := by
      change (∑' p : J × J, (M : ℝ) * (F p.1 * G p.2)) = _
      have hFs : ∑' p, F p = rapidCoefficientSeminorm weight n f :=
        (rapidCoefficient_norm_hasSum f n).tsum_eq
      have hGs : ∑' p, G p = rapidCoefficientSeminorm weight n g :=
        (rapidCoefficient_norm_hasSum g n).tsum_eq
      have hFG : (∑' p : J × J, F p.1 * G p.2) = (∑' j, F j) * (∑' k, G k) :=
        (hF.tsum_mul_tsum hG hProd).symm
      rw [tsum_mul_left, hFG, hFs, hGs, mul_assoc]

/-- The Fourier distribution's evaluation on a tensor of rapid tests,
regarded as a bilinear form. -/
def fourierKernelBilinear (hw : ∀ j, 1 ≤ weight j)
    (a : FourierDistribution (productWeight weight)) :
    RapidCoefficientSpace weight →ₗ[ℝ] RapidCoefficientSpace weight →ₗ[ℝ] ℝ where
  toFun f :=
    { toFun := fun g ↦ a.pair (rapidCoefficientTensor hw f g)
      map_add' := by
        intro g h
        change (∑' p : J × J, a.coeff p * (f.1 0 p.1 * (g.1 0 p.2 + h.1 0 p.2))) = _
        simp only [mul_add]
        exact (a.pair_summable (rapidCoefficientTensor hw f g)).tsum_add
          (a.pair_summable (rapidCoefficientTensor hw f h))
      map_smul' := by
        intro r g
        change (∑' p : J × J, a.coeff p * (f.1 0 p.1 * (r * g.1 0 p.2))) =
          r * ∑' p : J × J, a.coeff p * (f.1 0 p.1 * g.1 0 p.2)
        rw [← tsum_mul_left]
        exact tsum_congr fun p ↦ by ring }
  map_add' := by
    intro f g
    ext h
    change (∑' p : J × J, a.coeff p * ((f.1 0 p.1 + g.1 0 p.1) * h.1 0 p.2)) = _
    simp only [add_mul, mul_add]
    exact (a.pair_summable (rapidCoefficientTensor hw f h)).tsum_add
      (a.pair_summable (rapidCoefficientTensor hw g h))
  map_smul' := by
    intro r f
    ext g
    change (∑' p : J × J, a.coeff p * ((r * f.1 0 p.1) * g.1 0 p.2)) =
      r * ∑' p : J × J, a.coeff p * (f.1 0 p.1 * g.1 0 p.2)
    rw [← tsum_mul_left]
    exact tsum_congr fun p ↦ by ring

theorem fourierKernelBilinear_symm (hw : ∀ j, 1 ≤ weight j)
    {a : FourierDistribution (productWeight weight)}
    (ha : ∀ j k, a.coeff (j, k) = a.coeff (k, j)) (f g : RapidCoefficientSpace weight) :
    fourierKernelBilinear hw a f g = fourierKernelBilinear hw a g f := by
  change (∑' p : J × J, a.coeff p * (f.1 0 p.1 * g.1 0 p.2)) =
    ∑' p : J × J, a.coeff p * (g.1 0 p.1 * f.1 0 p.2)
  rw [← (Equiv.prodComm J J).tsum_eq (fun p ↦ a.coeff p * (g.1 0 p.1 * f.1 0 p.2))]
  refine tsum_congr fun p ↦ ?_
  rw [show (Equiv.prodComm J J p) = (p.2, p.1) from rfl, ← ha p.1 p.2, mul_comm (g.1 0 p.2)]

theorem fourierKernelBilinear_basis [DecidableEq J] (hw : ∀ j, 1 ≤ weight j)
    (a : FourierDistribution (productWeight weight)) (j k : J) :
    fourierKernelBilinear hw a (rapidCoefficientBasis weight j) (rapidCoefficientBasis weight k) =
      a.coeff (j, k) := by
  rw [show fourierKernelBilinear hw a (rapidCoefficientBasis weight j) (rapidCoefficientBasis weight k) =
    ∑' p : J × J, a.coeff p * (((rapidCoefficientBasis weight j).1 0) p.1 *
      ((rapidCoefficientBasis weight k).1 0) p.2) from rfl]
  rw [tsum_eq_single (j, k)]
  · simp [rapidCoefficientBasis, lp.coeFn_single]
  · rintro ⟨x, y⟩ hxy
    by_cases h : x = j
    · have h' : y ≠ k := fun he ↦ hxy (Prod.ext h he)
      simp [rapidCoefficientBasis, lp.coeFn_single, Pi.single_eq_of_ne h']
    · simp [rapidCoefficientBasis, lp.coeFn_single, Pi.single_eq_of_ne h]

theorem continuous_fourierKernelBilinear_diag (hw : ∀ j, 1 ≤ weight j)
    (a : FourierDistribution (productWeight weight)) :
    Continuous (fun f ↦ fourierKernelBilinear hw a f f) := by
  obtain ⟨⟨n, M⟩, ha⟩ := a.2
  let B := fourierKernelBilinear hw a
  let p := rapidCoefficientSeminorm weight n
  have hp : Continuous p := by
    change Continuous (fun f : RapidCoefficientSpace weight ↦ ‖f.1 n‖)
    exact continuous_norm.comp ((continuous_apply n).comp continuous_subtype_val)
  apply continuous_iff_continuousAt.mpr
  intro f
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hLe (g : RapidCoefficientSpace weight) :
      ‖B g g - B f f‖ ≤ ((M : ℝ) * p g) * p (g - f) + (M : ℝ) * p (g - f) * p f := by
    have hsub : B g g - B f f = B g (g - f) + B (g - f) f := by
      rw [map_sub, map_sub, LinearMap.sub_apply]
      ring
    rw [hsub]
    exact (norm_add_le _ _).trans (add_le_add (kernel_tensor_norm_le hw a ha g (g - f))
      (kernel_tensor_norm_le hw a ha (g - f) f))
  have hZero : Tendsto (fun g ↦ p (g - f)) (𝓝 f) (𝓝 0) := by
    have hc : Continuous (fun g : RapidCoefficientSpace weight ↦ g - f) :=
      continuous_id.sub continuous_const
    simpa only [Function.comp_apply, sub_self, map_zero] using
      ((hp.comp hc).continuousAt (x := f)).tendsto
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hLe (by
    simpa only [mul_zero, zero_mul, zero_add] using
      ((tendsto_const_nhds.mul (hp.continuousAt (x := f)).tendsto).mul hZero).add
        ((tendsto_const_nhds.mul hZero).mul tendsto_const_nhds))

abbrev UnitTorusRapidCoefficientSpace := RapidCoefficientSpace unitTorusModeWeight

def unitTorusKernelQuadratic (a : UnitTorusSymmetricKernel)
    (f : UnitTorusRapidCoefficientSpace) : ℝ :=
  fourierKernelBilinear one_le_unitTorusModeWeight a.1 f f

theorem continuous_unitTorusKernelQuadratic (f : UnitTorusRapidCoefficientSpace) :
    Continuous (fun a : UnitTorusSymmetricKernel ↦ unitTorusKernelQuadratic a f) :=
  (FourierDistribution.continuous_pair (rapidCoefficientTensor one_le_unitTorusModeWeight f f)).comp
    continuous_subtype_val

private theorem unitTorusKernelQuadratic_smul (a : UnitTorusSymmetricKernel)
    (f : UnitTorusRapidCoefficientSpace) (r : ℝ) :
    unitTorusKernelQuadratic a (r • f) = r ^ 2 * unitTorusKernelQuadratic a f := by
  simp only [unitTorusKernelQuadratic, map_smul, LinearMap.smul_apply, smul_eq_mul, sq,
    mul_assoc]

/-- Compact containment of the sequence of symmetric kernel variables follows
from convergence of the scalar characteristic functions of their diagonal
rapid-test pairings, evaluated at frequency one. Scaling the test and taking
complex conjugates covers every real frequency. -/
theorem unitTorusSymmetricKernel_uniform_compact_of_testedCharacteristic
    {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    (u : ℕ → Ω → UnitTorusSymmetricKernel) (limit : UnitTorusRapidCoefficientSpace → Ω → ℝ)
    (hu : ∀ n, Measurable (u n)) (hLimit : ∀ f, Measurable (limit f))
    (hChar : ∀ f : UnitTorusRapidCoefficientSpace,
      Tendsto (fun n ↦ testedCharacteristic (P : Measure Ω)
        (fun ω ↦ unitTorusKernelQuadratic (u n ω) f) 1) atTop
        (𝓝 (testedCharacteristic (P : Measure Ω) (limit f) 1)))
    (hScale : ∀ (f : UnitTorusRapidCoefficientSpace) (r : ℝ),
      limit (r • f) =ᵐ[(P : Measure Ω)] fun ω ↦ r ^ 2 * limit f ω) :
    ∀ δ > (0 : ℝ≥0∞), ∃ K : Set UnitTorusSymmetricKernel,
      IsCompact K ∧ ∀ n, (P : Measure Ω) (u n ⁻¹' Kᶜ) ≤ δ := by
  let e : ℕ ≃ RealTorusMode := Classical.choice (inferInstance : Nonempty (ℕ ≃ RealTorusMode))
  let B (n : ℕ) (ω : Ω) := fourierKernelBilinear one_le_unitTorusModeWeight (u n ω).1
  have hB (n : ℕ) (f g : UnitTorusRapidCoefficientSpace) : Measurable fun ω ↦ B n ω f g := by
    have hc : Continuous (fun a : UnitTorusSymmetricKernel ↦
        a.1.pair (rapidCoefficientTensor one_le_unitTorusModeWeight f g)) :=
      (FourierDistribution.continuous_pair
        (rapidCoefficientTensor one_le_unitTorusModeWeight f g)).comp continuous_subtype_val
    exact hc.measurable.comp (hu n)
  have hSum : Summable (fun j ↦ (unitTorusModeWeight j ^ 4)⁻¹) := by
    refine (ENNReal.summable_toReal unitTorusModeWeight_inverse_sum.ne).congr fun j ↦ ?_
    rw [ENNReal.toReal_ofReal (sq_nonneg _), inv_pow, ← pow_mul]
  have hScalar (η : ℝ) (hη : 0 < η) (f : UnitTorusRapidCoefficientSpace) :
      ∃ M : ℕ, ∀ n, (P : Measure Ω).real {ω | (M : ℝ) < |B n ω f f|} ≤ η := by
    let U (n : ℕ) (ω : Ω) := unitTorusKernelQuadratic (u n ω) f
    let V := limit f
    have hU (n : ℕ) : Measurable (U n) := hB n f f
    have hV : Measurable V := hLimit f
    let μ (n : ℕ) := P.map (hU n).aemeasurable
    let ν := P.map hV.aemeasurable
    have hPos (t : ℝ) (ht : 0 ≤ t) :
        Tendsto (fun n ↦ charFun (μ n : Measure ℝ) t) atTop
          (𝓝 (charFun (ν : Measure ℝ) t)) := by
      have hTest (a : Ω → UnitTorusSymmetricKernel) (ha : Measurable a) :
          testedCharacteristic (P : Measure Ω)
            (fun ω ↦ unitTorusKernelQuadratic (a ω) (Real.sqrt t • f)) 1 =
          charFun ((P : Measure Ω).map (fun ω ↦ unitTorusKernelQuadratic (a ω) f)) t := by
        have hMeas : Measurable (fun ω ↦ unitTorusKernelQuadratic (a ω) f) :=
          (continuous_unitTorusKernelQuadratic f).measurable.comp ha
        rw [← testedCharacteristic_eq_charFun hMeas]
        simp only [testedCharacteristic, unitTorusKernelQuadratic_smul, Real.sq_sqrt ht, one_mul]
      have h := hChar (Real.sqrt t • f)
      have hTestLimit : testedCharacteristic (P : Measure Ω) (limit (Real.sqrt t • f)) 1 =
          charFun ((P : Measure Ω).map V) t := by
        rw [← testedCharacteristic_eq_charFun hV, testedCharacteristic, testedCharacteristic]
        apply integral_congr_ae
        filter_upwards [hScale f (Real.sqrt t)] with ω hω
        rw [hω, Real.sq_sqrt ht, one_mul]
      simp_rw [hTest _ (hu _), hTestLimit] at h
      exact h
    have hAll (t : ℝ) :
        Tendsto (fun n ↦ charFun (μ n : Measure ℝ) t) atTop
          (𝓝 (charFun (ν : Measure ℝ) t)) := by
      by_cases ht : 0 ≤ t
      · exact hPos t ht
      · have ht' : 0 ≤ -t := by linarith
        have h := Complex.continuous_conj.continuousAt.tendsto.comp (hPos (-t) ht')
        have hEq (m : Measure ℝ) : (starRingEnd ℂ) (charFun m (-t)) = charFun m t := by
          simpa only [neg_neg] using (charFun_neg (μ := m) (-t)).symm
        change Tendsto (fun n ↦ (starRingEnd ℂ) (charFun (μ n : Measure ℝ) (-t))) atTop
          (𝓝 ((starRingEnd ℂ) (charFun (ν : Measure ℝ) (-t)))) at h
        simpa only [hEq] using h
    obtain ⟨M, hM⟩ := scalarProbabilityMeasure_uniform_tail_of_charFun μ ν hAll hη
    refine ⟨M, fun n ↦ ?_⟩
    have hn := hM n
    change ((P : Measure Ω).map (U n)).real {x | (M : ℝ) < |x|} ≤ η at hn
    rw [measureReal_def, Measure.map_apply (hU n) (measurableSet_lt measurable_const
      continuous_abs.measurable)] at hn
    exact hn
  intro δ hδ
  obtain ⟨K, hK, hTail⟩ := fourierKernel_compact_of_quadraticTail e one_le_unitTorusModeWeight
    hSum (P : Measure Ω) B hB
    (fun n ω ↦ continuous_fourierKernelBilinear_diag one_le_unitTorusModeWeight (u n ω).1)
    (fun n ω ↦ fourierKernelBilinear_symm one_le_unitTorusModeWeight (u n ω).2)
    (fun n ω ↦ (u n ω).1)
    (fun n ↦ ae_of_all _ fun ω j k ↦
      (fourierKernelBilinear_basis one_le_unitTorusModeWeight (u n ω).1 j k).symm)
    hScalar δ hδ
  have hKC := unitTorusSymmetricKernel_isClosed.isClosedEmbedding_subtypeVal.isCompact_preimage hK
  exact ⟨Subtype.val ⁻¹' K, hKC, hTail⟩

/-- The target scalar limits can be the diagonal pairings of a single
symmetric Fourier distribution. -/
theorem unitTorusSymmetricKernel_uniform_compact_of_pairing_limit
    {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    (u : ℕ → Ω → UnitTorusSymmetricKernel) (v : Ω → UnitTorusSymmetricKernel)
    (hu : ∀ n, Measurable (u n)) (hv : Measurable v)
    (hChar : ∀ f : UnitTorusRapidCoefficientSpace,
      Tendsto (fun n ↦ testedCharacteristic (P : Measure Ω)
        (fun ω ↦ unitTorusKernelQuadratic (u n ω) f) 1) atTop
        (𝓝 (testedCharacteristic (P : Measure Ω) (fun ω ↦ unitTorusKernelQuadratic (v ω) f) 1))) :
    ∀ δ > (0 : ℝ≥0∞), ∃ K : Set UnitTorusSymmetricKernel,
      IsCompact K ∧ ∀ n, (P : Measure Ω) (u n ⁻¹' Kᶜ) ≤ δ :=
  unitTorusSymmetricKernel_uniform_compact_of_testedCharacteristic P u
    (fun f ω ↦ unitTorusKernelQuadratic (v ω) f) hu
    (fun f ↦ (continuous_unitTorusKernelQuadratic f).measurable.comp hv) hChar
    (fun f r ↦ ae_of_all _ fun ω ↦ unitTorusKernelQuadratic_smul (v ω) f r)

end
end FixedMass
