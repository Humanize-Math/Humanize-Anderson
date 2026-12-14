import PAM4D.TorusNumericalParametrix
import PAM4D.TorusHeatMultiplier
import PAM4D.PhysicalPropagatorTerminal
import PAM4D.PhysicalVertexPath

/-!
# Transfer of the terminal vertex to the physical Hilbert space

The samplewise continuous-function construction and the Hilbert-space
parametrix use the same Green and multiplication factors. The canonical
continuous inclusion intertwines every coefficient of their polynomials.
-/

open Function MeasureTheory Polynomial Set Submodule
open scoped BigOperators ComplexConjugate ContinuousMap ENNReal InnerProductSpace Polynomial

noncomputable section
namespace PAM4D

variable {L : ℝ} [Fact (0 < L)]

/-- Continuous functions as elements of physical Haar `L²`. -/
def torusContinuousToL2 : C(PAMTorus L, ℂ) →L[ℂ] PhysicalTorusL2 L :=
  ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (PAMTorus L)) ℂ

theorem torusFourierMonomial_sub (k : Grid 4) (x y : PAMTorus L) :
    torusFourierMonomial k (x - y) = torusFourierMonomial k x * compactTorusCharacter L k y := by
  have h := torusOperatorModeFn_sub (L := L) k x y
  change ((L⁻¹ ^ 2 : ℝ) : ℂ) * torusFourierMonomial k (x - y) =
    (((L⁻¹ ^ 2 : ℝ) : ℂ) * torusFourierMonomial k x) * compactTorusCharacter L k y at h
  rw [mul_assoc] at h
  exact mul_left_cancel₀ (by exact_mod_cast pow_ne_zero 2 (inv_ne_zero (Fact.out : 0 < L).ne')) h

theorem angledConvolutionResolvent4_monomial {u m : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re)
    (hmu : 0 < (m * u).re) (k : Grid 4) :
    angledConvolutionResolvent4 L hu huRe m hmu (torusFourierMonomial k) =
      torusFreeResolventSymbol L m k • torusFourierMonomial k := by
  ext x
  change (∫ y, angledResolventHeat4 L u m y * torusFourierMonomial k (x - y)) =
    torusFreeResolventSymbol L m k * torusFourierMonomial k x
  simp_rw [torusFourierMonomial_sub, mul_left_comm _ (torusFourierMonomial k x)]
  rw [integral_const_mul, angledResolventHeat4_fourierMultiplier L hu huRe m hmu]
  exact mul_comm _ _

theorem torusFreeResolvent_mode (m : ℂ) (hm : 0 < m.re) (k : Grid 4) :
    torusFreeResolvent (L := L) m hm (torusOperatorMode L k) =
      torusFreeResolventSymbol L m k • torusOperatorMode L k := by
  let e := torusOperatorFourierBasis L
  apply e.repr.injective
  ext j
  rw [show e = torusOperatorFourierBasis L from rfl, torusFreeResolvent_repr, map_smul]
  change _ = _
  rw [lp.coeFn_smul]
  classical
  rw [← torusOperatorFourierBasis_apply, HilbertBasis.repr_self, lp.coeFn_single, Pi.single_apply]
  split_ifs with h
  · subst j; simp
  · simp [Pi.single_apply, h, Ne.symm h]

/-- The terminal angled propagator is the actual massive Hilbert resolvent
on the dense space of continuous torus functions. -/
theorem torusContinuousToL2_resolvent {u m : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re)
    (hmu : 0 < (m * u).re) (hm : 0 < m.re) (f : C(PAMTorus L, ℂ)) :
    torusContinuousToL2 (angledConvolutionResolvent4 L hu huRe m hmu f) =
      torusFreeResolvent m hm (torusContinuousToL2 f) := by
  have hd : Dense (span ℂ (range (torusFourierMonomial (L := L))) : Set C(PAMTorus L, ℂ)) := by
    rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe, torusFourierMonomial_dense]
    rfl
  have he : torusContinuousToL2.comp (angledConvolutionResolvent4 L hu huRe m hmu) =
      (torusFreeResolvent m hm).comp torusContinuousToL2 := by
    apply ContinuousLinearMap.ext_on hd
    rintro - ⟨k, rfl⟩
    simp only [ContinuousLinearMap.comp_apply, angledConvolutionResolvent4_monomial, map_smul]
    rw [show torusContinuousToL2 (torusFourierMonomial (L := L) k) = _ from torusOperatorMode_toLp k,
      map_smul, torusFreeResolvent_mode, smul_comm]
  exact DFunLike.congr_fun he f

theorem torusContinuousToL2_multiplication (V f : C(PAMTorus L, ℂ)) :
    torusContinuousToL2 (V * f) = torusMultiplication V (torusContinuousToL2 f) := by
  apply Lp.ext
  filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2)
    (volume : Measure (PAMTorus L)) (V * f), ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2)
    (volume : Measure (PAMTorus L)) f, torusMultiplication_coe V (torusContinuousToL2 f)] with x h₁ h₂ h₃
  exact h₁.trans (h₃.trans (congrArg (fun z : ℂ ↦ V x * z) h₂)).symm

private abbrev TorusContinuousOperator (L : ℝ) := C(PAMTorus L, ℂ) →L[ℂ] C(PAMTorus L, ℂ)

private def TorusCoeffIntertwines (p : (TorusContinuousOperator L)[X]) (q : (PhysicalTorusOperator L)[X]) : Prop :=
  ∀ j f, torusContinuousToL2 (p.coeff j f) = q.coeff j (torusContinuousToL2 f)

private theorem TorusCoeffIntertwines.add {p r : (TorusContinuousOperator L)[X]}
    {q s : (PhysicalTorusOperator L)[X]} (hp : TorusCoeffIntertwines p q) (hr : TorusCoeffIntertwines r s) :
    TorusCoeffIntertwines (p + r) (q + s) := by
  intro j f
  rw [coeff_add, coeff_add, ContinuousLinearMap.add_apply, ContinuousLinearMap.add_apply, map_add, hp, hr]

private theorem TorusCoeffIntertwines.sub {p r : (TorusContinuousOperator L)[X]}
    {q s : (PhysicalTorusOperator L)[X]} (hp : TorusCoeffIntertwines p q) (hr : TorusCoeffIntertwines r s) :
    TorusCoeffIntertwines (p - r) (q - s) := by
  intro j f
  rw [coeff_sub, coeff_sub, ContinuousLinearMap.sub_apply, ContinuousLinearMap.sub_apply, map_sub, hp, hr]

private theorem TorusCoeffIntertwines.mul {p r : (TorusContinuousOperator L)[X]}
    {q s : (PhysicalTorusOperator L)[X]} (hp : TorusCoeffIntertwines p q) (hr : TorusCoeffIntertwines r s) :
    TorusCoeffIntertwines (p * r) (q * s) := by
  intro j f
  simp only [coeff_mul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.mul_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (hp i.1 _).trans (congrArg (q.coeff i.1) (hr i.2 f))

private theorem TorusCoeffIntertwines.sum {I : Type*} (S : Finset I) (p : I → (TorusContinuousOperator L)[X])
    (q : I → (PhysicalTorusOperator L)[X]) (h : ∀ i ∈ S, TorusCoeffIntertwines (p i) (q i)) :
    TorusCoeffIntertwines (∑ i ∈ S, p i) (∑ i ∈ S, q i) := by
  intro j f
  simp only [finset_sum_coeff, ContinuousLinearMap.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun i hi ↦ h i hi j f

private theorem TorusCoeffIntertwines.monomial (j : ℕ) {A : TorusContinuousOperator L} {B : PhysicalTorusOperator L}
    (h : ∀ f, torusContinuousToL2 (A f) = B (torusContinuousToL2 f)) :
    TorusCoeffIntertwines (monomial j A) (monomial j B) := by
  intro n f
  by_cases hn : j = n
  · subst n
    simpa only [coeff_monomial, if_pos rfl] using h f
  · simp only [coeff_monomial, if_neg hn, ContinuousLinearMap.zero_apply, map_zero]

private theorem TorusCoeffIntertwines.pow {p : (TorusContinuousOperator L)[X]} {q : (PhysicalTorusOperator L)[X]}
    (h : TorusCoeffIntertwines p q) (n : ℕ) : TorusCoeffIntertwines (p ^ n) (q ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, ← C_1, ← C_1, ← monomial_zero_left, ← monomial_zero_left]
    exact TorusCoeffIntertwines.monomial 0 (fun _ ↦ rfl)
  | succ n ih => simpa only [pow_succ] using ih.mul h

private theorem torusContinuousPotential_eq (X : C(PAMTorus L, ℂ)) (g : ℂ) (Q : Finset ℕ) (B : ℕ → ℂ) :
    uvBoundedPotential X (monomial 1 g) (∑ q ∈ Q, monomial (2 * q) (B q)) =
      monomial 1 (uvBoundedMultiplication (g • X)) -
        ∑ q ∈ Q, monomial (2 * q) (algebraMap ℂ (TorusContinuousOperator L) (B q)) := by
  simp only [uvBoundedPotential, Polynomial.map_neg, sub_eq_add_neg, Polynomial.map_monomial,
    C_mul_monomial, Polynomial.map_sum]
  congr 1
  · congr 1
    ext f x
    change X x * (g * f x) = (g * X x) * f x
    ring

/-- The spatial integrals defining the terminal vertex give the same
coefficients when realized as bounded operators on physical Haar `L²`. -/
theorem torusContinuousToL2_vertex_coefficient_withGreen
    (K : TorusContinuousOperator L) (G : PhysicalTorusOperator L)
    (hGreen : ∀ f, torusContinuousToL2 (K f) = G (torusContinuousToL2 f))
    (N j : ℕ) (X : C(PAMTorus L, ℂ))
    (g : ℂ) (Q : Finset ℕ) (B : ℕ → ℂ) (f : C(PAMTorus L, ℂ)) :
    let V := finiteVertex N (uvBoundedPotential X (monomial 1 g) (∑ q ∈ Q, monomial (2 * q) (B q))) (C K)
    let U := torusPotentialPolynomial (torusMultiplication (g • X)) Q
      (fun q ↦ algebraMap ℂ (PhysicalTorusOperator L) (B q))
    torusContinuousToL2 (V.coeff j f) =
      (finiteVertex N U (C G)).coeff j (torusContinuousToL2 f) := by
  intro V U
  let W := uvBoundedPotential X (monomial 1 g) (∑ q ∈ Q, monomial (2 * q) (B q))
  have hG : TorusCoeffIntertwines (C K) (C G) := by
    rw [← monomial_zero_left, ← monomial_zero_left]
    exact TorusCoeffIntertwines.monomial 0 hGreen
  have hU : TorusCoeffIntertwines W U := by
    dsimp only [W, U]
    rw [torusContinuousPotential_eq, torusPotentialPolynomial]
    refine (TorusCoeffIntertwines.monomial 1 (torusContinuousToL2_multiplication (g • X))).sub ?_
    apply TorusCoeffIntertwines.sum
    intro q _
    exact TorusCoeffIntertwines.monomial (2 * q) (fun f ↦ map_smul torusContinuousToL2 (B q) f)
  have hV : TorusCoeffIntertwines (finiteVertex N W (C K)) (finiteVertex N U (C G)) := by
    simp only [finiteVertex_eq_sum]
    exact TorusCoeffIntertwines.sum _ _ _ (fun n _ ↦ ((hU.mul hG).pow n).mul hU)
  exact hV j f

theorem torusContinuousToL2_vertex_coefficient {u m : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re)
    (hmu : 0 < (m * u).re) (hm : 0 < m.re) (N j : ℕ) (X : C(PAMTorus L, ℂ))
    (g : ℂ) (Q : Finset ℕ) (B : ℕ → ℂ) (f : C(PAMTorus L, ℂ)) :
    let K := angledConvolutionResolvent4 L hu huRe m hmu
    let V := finiteVertex N (uvBoundedPotential X (monomial 1 g) (∑ q ∈ Q, monomial (2 * q) (B q))) (C K)
    let U := torusPotentialPolynomial (torusMultiplication (g • X)) Q
      (fun q ↦ algebraMap ℂ (PhysicalTorusOperator L) (B q))
    torusContinuousToL2 (V.coeff j f) =
      (finiteVertex N U (C (torusFreeResolvent m hm))).coeff j (torusContinuousToL2 f) :=
  torusContinuousToL2_vertex_coefficient_withGreen _ _ (torusContinuousToL2_resolvent hu huRe hmu hm)
    N j X g Q B f

/-- Coefficients of the actual Hilbert parametrix restrict to the same
finite stochastic terminal vertex used in the tagged covariance. -/
theorem torusContinuousToL2_parametrix_coefficient_withGreen
    (K : TorusContinuousOperator L) (G : PhysicalTorusOperator L)
    (hGreen : ∀ f, torusContinuousToL2 (K f) = G (torusContinuousToL2 f))
    (N j : ℕ) (X : C(PAMTorus L, ℂ))
    (g : ℂ) (Q : Finset ℕ) (B : ℕ → ℂ) (f : C(PAMTorus L, ℂ)) :
    let V := finiteVertex N (uvBoundedPotential X (monomial 1 g) (∑ q ∈ Q, monomial (2 * q) (B q))) (C K)
    let U := torusPotentialPolynomial (torusMultiplication (g • X)) Q
      (fun q ↦ algebraMap ℂ (PhysicalTorusOperator L) (B q))
    torusContinuousToL2 ((C K + C K * V * C K).coeff j f) =
      (torusParametrixPolynomial N G U).coeff j (torusContinuousToL2 f) := by
  intro V U
  have hG : TorusCoeffIntertwines (C K) (C G) := by
    rw [← monomial_zero_left, ← monomial_zero_left]
    exact TorusCoeffIntertwines.monomial 0 hGreen
  have hV : TorusCoeffIntertwines V (finiteVertex N U (C G)) :=
    fun n a ↦ torusContinuousToL2_vertex_coefficient_withGreen K G hGreen N n X g Q B a
  rw [torusParametrixPolynomial_eq]
  exact (hG.add ((hG.mul hV).mul hG)) j f

theorem torusContinuousToL2_parametrix_coefficient {u m : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re)
    (hmu : 0 < (m * u).re) (hm : 0 < m.re) (N j : ℕ) (X : C(PAMTorus L, ℂ))
    (g : ℂ) (Q : Finset ℕ) (B : ℕ → ℂ) (f : C(PAMTorus L, ℂ)) :
    let K := angledConvolutionResolvent4 L hu huRe m hmu
    let V := finiteVertex N (uvBoundedPotential X (monomial 1 g) (∑ q ∈ Q, monomial (2 * q) (B q))) (C K)
    let U := torusPotentialPolynomial (torusMultiplication (g • X)) Q
      (fun q ↦ algebraMap ℂ (PhysicalTorusOperator L) (B q))
    torusContinuousToL2 ((C K + C K * V * C K).coeff j f) =
      (torusParametrixPolynomial N (torusFreeResolvent m hm) U).coeff j (torusContinuousToL2 f) :=
  torusContinuousToL2_parametrix_coefficient_withGreen _ _ (torusContinuousToL2_resolvent hu huRe hmu hm)
    N j X g Q B f

/-- Matrix entries in the unit-normalized Haar basis are the continuous
Fourier tests divided by the physical torus volume. -/
theorem torusOperatorKernelCoeff_of_intertwines {J : PhysicalTorusOperator L}
    {A : TorusContinuousOperator L} (h : ∀ f, torusContinuousToL2 (A f) = J (torusContinuousToL2 f))
    (k l : Grid 4) :
    torusOperatorKernelCoeff J k l = ((L⁻¹ ^ 4 : ℝ) : ℂ) *
      ∫ x, conj (torusFourierMonomial k x) * A (torusFourierMonomial l) x := by
  let c : ℂ := ((L⁻¹ ^ 2 : ℝ) : ℂ)
  have hl : torusOperatorMode L l = c • torusContinuousToL2 (torusFourierMonomial l) := by
    rw [show torusContinuousToL2 (torusFourierMonomial l) = _ from torusOperatorMode_toLp l, smul_smul]
    have hc : c * ((L ^ 2 : ℝ) : ℂ) = 1 := by
      dsimp only [c]
      rw [← Complex.ofReal_mul, ← mul_pow, inv_mul_cancel₀ (Fact.out : 0 < L).ne', one_pow, Complex.ofReal_one]
    rw [hc, one_smul]
  rw [torusOperatorKernelCoeff, hl, map_smul, ← h, MeasureTheory.L2.inner_def, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [torusOperatorMode_coe (L := L) k,
    ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) (volume : Measure (PAMTorus L)) (A (torusFourierMonomial l)),
    Lp.coeFn_smul c (torusContinuousToL2 (A (torusFourierMonomial l)))] with x hk hx hs
  rw [hs, hk, RCLike.inner_apply']
  change conj (c * torusFourierMonomial k x) *
    (c * (torusContinuousToL2 (A (torusFourierMonomial l))) x) = _
  rw [show (torusContinuousToL2 (A (torusFourierMonomial l))) x = _ from hx,
    map_mul, show conj c = c from Complex.conj_ofReal _]
  dsimp only [c]
  push_cast
  ring

end PAM4D
