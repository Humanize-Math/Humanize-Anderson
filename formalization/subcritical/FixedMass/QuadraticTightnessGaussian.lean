import FixedMass.DistributionLaw
import FixedMass.QuadraticTightnessGreenSeries
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Evaluation of the limiting Gaussian kernel

The coordinate version and the Green-square observation agree almost surely.
The physical tensor expansion converges in Haar L². The white-noise
isometries transfer this convergence to L² of the noise space, where the
limit agrees with the pointwise absolutely convergent Fourier pairing.
-/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal Topology

namespace FixedMass

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private def greenGaussianL2 (W W' : WhiteNoiseLaw (volume : Measure UnitTorus) P) (b : ℝ) :
    RealTorusL2 →L[ℝ] Lp ℝ 2 P :=
  b⁻¹ • W.linearIsometry.toContinuousLinearMap +
    independentCoefficient b • W'.linearIsometry.toContinuousLinearMap

private theorem ae_greenGaussianL2 (W W' : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (b : ℝ) (g : RealTorusL2) :
    ⇑(greenGaussianL2 W W' b g) =ᵐ[P] gaussianProbe W W' b 0 g := by
  have hA := W.linearIsometry_coeFn (b⁻¹ • g)
  have hB := W'.linearIsometry_coeFn (independentCoefficient b • g)
  filter_upwards [hA, hB, Lp.coeFn_add (W.linearIsometry (b⁻¹ • g))
    (W'.linearIsometry (independentCoefficient b • g))] with ω ha hb hSum
  simp only [greenGaussianL2, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    LinearIsometry.coe_toContinuousLinearMap, ← map_smul]
  rw [hSum, Pi.add_apply, ha, hb]
  simp [gaussianProbe]

private theorem ae_coe_finset_sum {I : Type*} (X : I → Lp ℝ 2 P) (s : Finset I) :
    ⇑(∑ i ∈ s, X i) =ᵐ[P] fun ω ↦ ∑ i ∈ s, X i ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty, Pi.zero_apply] using (Lp.coeFn_zero ℝ 2 P)
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    filter_upwards [ih, Lp.coeFn_add (X j) (∑ i ∈ s, X i)] with ω hω hAdd
    rw [hAdd, Pi.add_apply, hω]

/-- A Fourier tensor sum in Haar L² gives the corresponding Gaussian
observation of the limiting kernel. -/
theorem ae_unitTorusGaussianKernel_pair_of_hasSum [IsFiniteMeasure P]
    (W W' : WhiteNoiseLaw (volume : Measure UnitTorus) P) (b m : ℝ) (hm : 0 < m)
    (t : FourierDistribution.RapidTest unitTorusKernelWeight) (q : RealTorusL2)
    (hQ : HasSum (fun p ↦ t.1 p • greenModeProduct m hm p.1 p.2) q) :
    (fun ω ↦ (unitTorusGaussianKernel W W' b m hm ω).1.pair t) =ᵐ[P]
      gaussianProbe W W' b 0 q := by
  let e : ℕ ≃ RealTorusMode × RealTorusMode :=
    Classical.choice (inferInstance : Nonempty (ℕ ≃ RealTorusMode × RealTorusMode))
  let R := greenGaussianL2 W W' b
  let a (p : RealTorusMode × RealTorusMode) := t.1 p
  let g (p : RealTorusMode × RealTorusMode) := greenModeProduct m hm p.1 p.2
  let x (p : RealTorusMode × RealTorusMode) := a p • R (g p)
  have hSeries : HasSum x (R q) := by
    have h := R.hasSum hQ
    refine h.congr_fun fun p ↦ ?_
    exact (R.map_smul (a p) (g p)).symm
  let X (n : ℕ) := ∑ i ∈ Finset.range n, x (e i)
  have hX : Tendsto X atTop (𝓝 (R q)) := (e.hasSum_iff.mpr hSeries).tendsto_sum_nat
  let F (ω : Ω) := (unitTorusGaussianKernel W W' b m hm ω).1.pair t
  have hTerm (p : RealTorusMode × RealTorusMode) :
      ⇑(x p) =ᵐ[P] fun ω ↦ a p * (unitTorusGaussianKernel W W' b m hm ω).1.coeff p := by
    filter_upwards [Lp.coeFn_smul (a p) (R (g p)), ae_greenGaussianL2 W W' b (g p),
      ae_coeff_unitTorusGaussianKernel W W' b m hm] with ω hs hG hC
    change (a p • R (g p)) ω = _
    rw [hs, Pi.smul_apply, smul_eq_mul, hG, hC p]
    rfl
  have hAE : ∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop (𝓝 (F ω)) := by
    filter_upwards [ae_all_iff.mpr hTerm, ae_all_iff.mpr
      (fun n : ℕ ↦ ae_coe_finset_sum (x ∘ e) (Finset.range n))] with ω hω hXω
    let c (p : RealTorusMode × RealTorusMode) :=
      (unitTorusGaussianKernel W W' b m hm ω).1.coeff p * a p
    have hS : HasSum c (F ω) :=
      ((unitTorusGaussianKernel W W' b m hm ω).1.pair_summable t).hasSum
    have hlim := (e.hasSum_iff.mpr hS).tendsto_sum_nat
    refine hlim.congr fun n ↦ ?_
    rw [show X n ω = ∑ i ∈ Finset.range n, x (e i) ω from hXω n]
    exact Finset.sum_congr rfl fun i _ ↦ by
      change c (e i) = x (e i) ω
      rw [hω (e i), mul_comm]
  have hM := tendstoInMeasure_of_tendsto_ae (fun n ↦ Lp.aestronglyMeasurable (X n)) hAE
  have hL := tendstoInMeasure_of_tendsto_Lp hX
  exact (tendstoInMeasure_ae_unique hM hL).trans (ae_greenGaussianL2 W W' b q)

/-- Every diagonal rapid Fourier test of the actual Gaussian kernel is the
physical Gaussian observation at its synthesized Green-square test. -/
theorem ae_unitTorusGaussianKernel_quadratic [IsFiniteMeasure P]
    (W W' : WhiteNoiseLaw (volume : Measure UnitTorus) P) (b m : ℝ) (hm : 0 < m)
    (f : UnitTorusRapidCoefficientSpace) :
    (fun ω ↦ unitTorusKernelQuadratic (unitTorusGaussianKernel W W' b m hm ω) f) =ᵐ[P]
      gaussianProbe W W' b 0 (unitTorusRapidPhysicalProbe m hm f).greenTest :=
  ae_unitTorusGaussianKernel_pair_of_hasSum W W' b m hm
    (rapidCoefficientTensor one_le_unitTorusModeWeight f f)
    (unitTorusRapidPhysicalProbe m hm f).greenTest (hasSum_unitTorusRapidPhysicalProbe_greenTest m hm f)

theorem testedCharacteristic_unitTorusGaussianKernel_quadratic [IsFiniteMeasure P]
    (W W' : WhiteNoiseLaw (volume : Measure UnitTorus) P) (b m : ℝ) (hm : 0 < m)
    (f : UnitTorusRapidCoefficientSpace) (t : ℝ) :
    testedCharacteristic P
        (fun ω ↦ unitTorusKernelQuadratic (unitTorusGaussianKernel W W' b m hm ω) f) t =
      testedCharacteristic P (gaussianProbe W W' b 0
        (unitTorusRapidPhysicalProbe m hm f).greenTest) t := by
  unfold testedCharacteristic
  exact integral_congr_ae ((ae_unitTorusGaussianKernel_quadratic W W' b m hm f).mono
    fun _ hω ↦ congrArg (fun x : ℝ ↦ Complex.exp (((t * x : ℝ) : ℂ) * Complex.I)) hω)

theorem unitTorusObservedDistribution_kernelQuadratic
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (m strength ε : ℝ) (hm : 0 < m) (R : Ω → UnitTorusOperator)
    (f : UnitTorusRapidCoefficientSpace) (ω : Ω) :
    unitTorusKernelQuadratic (unitTorusObservedDistribution W m strength ε hm R ω).2 f =
      normalizedMatrix m strength ε hm (R ω) (unitTorusRapidPhysicalProbe m hm f).test
        (unitTorusRapidPhysicalProbe m hm f).test :=
  unitTorusKernelQuadratic_operatorDistribution _ f

end
end FixedMass
