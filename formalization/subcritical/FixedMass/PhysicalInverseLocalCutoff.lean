import FixedMass.PhysicalInverseLocalMultiplication
import PAM4D.TorusInitialDataSmooth

/-! Classical periodic derivatives and the Fourier generator used in the cutoff argument. -/

open Filter Function MeasureTheory PAM4D Set Submodule
open scoped BigOperators ComplexConjugate ContDiff ContinuousMap ENNReal InnerProductSpace Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem unitRepresentative_mem_closedCell (z : UnitTorus) :
    torusRepresentative4 1 z ∈ Icc (0 : Coordinates 4) (fun _ => 1) := by
  have hz (i : Fin 4) : torusRepresentative4 1 z i ∈ Ico (0 : ℝ) 1 := by
    simpa only [zero_add] using ((AddCircle.measurableEquivIco 1 0) (z i)).property
  exact ⟨fun i => (hz i).1, fun i => (hz i).2.le⟩

private theorem unitRepresentative_projection_ae :
    (fun x => torusRepresentative4 1 (torusProjection4 1 x)) =ᵐ[periodMeasure4 1] id := by
  filter_upwards [ae_restrict_mem (periodCell_measurable (n := 4) zero_lt_one)] with x hx
  rw [periodCell_eq_pi (show 0 < (1 : ℝ) from zero_lt_one)] at hx
  funext i
  let u : Ico (0 : ℝ) (0 + 1) := ⟨x i, by simpa only [zero_add] using hx i (mem_univ i)⟩
  exact congrArg Subtype.val ((AddCircle.measurableEquivIco 1 0).apply_symm_apply u)

/-- Coordinate jet evaluated on the half-open fundamental cell. -/
def unitCutoffJet (F : C(UnitTorus, ℂ)) (j : Fin 4) (n : ℕ) (z : UnitTorus) : ℂ :=
  smoothDirectionalJet (Pi.single j (1 : ℝ)) (fun x => F (torusProjection4 1 x)) n
    (torusRepresentative4 1 z)

theorem measurable_unitCutoffJet (F : C(UnitTorus, ℂ))
    (hF : ContDiff ℝ ∞ (fun x => F (torusProjection4 1 x))) (j : Fin 4) (n : ℕ) :
    Measurable (unitCutoffJet F j n) :=
  ((smoothDirectionalJet_contDiff _ hF n).continuous.measurable).comp
    (torusRepresentative4_measurable 1)

theorem bounded_unitCutoffJet (F : C(UnitTorus, ℂ))
    (hF : ContDiff ℝ ∞ (fun x => F (torusProjection4 1 x))) (j : Fin 4) (n : ℕ) :
    ∃ B : ℝ, ∀ z, ‖unitCutoffJet F j n z‖ ≤ B := by
  let J := smoothDirectionalJet (Pi.single j (1 : ℝ)) (fun x => F (torusProjection4 1 x)) n
  have hJ : Continuous J := (smoothDirectionalJet_contDiff _ hF n).continuous
  obtain ⟨B,hB⟩ := (torusSmooth_compactCell (L := 1) zero_lt_one).1.exists_bound_of_continuousOn
    hJ.continuousOn
  exact ⟨B,fun z => hB _ (unitRepresentative_mem_closedCell z)⟩

private theorem unitCutoffJet_memLp (F : C(UnitTorus, ℂ))
    (hF : ContDiff ℝ ∞ (fun x => F (torusProjection4 1 x))) (j : Fin 4) (n : ℕ) :
    MemLp (unitCutoffJet F j n) 2 (volume : Measure UnitTorus) := by
  obtain ⟨B,hB⟩ := bounded_unitCutoffJet F hF j n
  exact MemLp.of_bound (measurable_unitCutoffJet F hF j n).aestronglyMeasurable B (.of_forall hB)

def unitCutoffJetL2 (F : C(UnitTorus, ℂ))
    (hF : ContDiff ℝ ∞ (fun x => F (torusProjection4 1 x))) (j : Fin 4) (n : ℕ) :
    UnitTorusL2 :=
  (unitCutoffJet_memLp F hF j n).toLp (unitCutoffJet F j n)

theorem unitCutoffJetL2_coe (F : C(UnitTorus, ℂ))
    (hF : ContDiff ℝ ∞ (fun x => F (torusProjection4 1 x))) (j : Fin 4) (n : ℕ) :
    ⇑(unitCutoffJetL2 F hF j n) =ᵐ[(volume : Measure UnitTorus)] unitCutoffJet F j n :=
  MemLp.coeFn_toLp _

theorem unitCutoffJetL2_repr (F : C(UnitTorus, ℂ))
    (hF : ContDiff ℝ ∞ (fun x => F (torusProjection4 1 x))) (j : Fin 4) (n : ℕ)
    (k : Grid 4) :
    (torusOperatorFourierBasis 1).repr (unitCutoffJetL2 F hF j n) k =
      (Complex.I * (periodicFrequency 1 k j : ℂ)) ^ n *
        (torusOperatorFourierBasis 1).repr (torusInitialDataL2 F) k := by
  have hf : ⇑(torusInitialDataL2 F) =ᵐ[volume] F :=
    ContinuousMap.coeFn_toLp (𝕜 := ℂ) (volume : Measure UnitTorus) F
  have heF : (∫ x : UnitTorus, conj (torusOperatorModeFn 1 k x) * F x) =
      (torusOperatorFourierBasis 1).repr (torusInitialDataL2 F) k := by
    rw [torusSmoothBasis_repr]
    exact integral_congr_ae (hf.symm.mono (fun _ hx => congrArg (_ * ·) hx))
  rw [torusSmoothBasis_repr,
    integral_congr_ae ((unitCutoffJetL2_coe F hF j n).mono (fun _ hx => congrArg (_ * ·) hx))]
  have hM : Measurable (fun z : UnitTorus =>
      conj (torusOperatorModeFn 1 k z) * unitCutoffJet F j n z) :=
    ((Complex.continuous_conj.comp (torusSmoothMode_continuous k)).measurable).mul
      (measurable_unitCutoffJet F hF j n)
  have hP := torusProjection4_measurePreserving 1
  have hMove : (∫ z : UnitTorus, conj (torusOperatorModeFn 1 k z) * unitCutoffJet F j n z) =
      ∫ x, conj (torusOperatorModeFn 1 k (torusProjection4 1 x)) *
        unitCutoffJet F j n (torusProjection4 1 x) ∂periodMeasure4 1 := by
    rw [← hP.map_eq, integral_map hP.measurable.aemeasurable hM.aestronglyMeasurable]
  rw [hMove, ← heF, ← torusSmoothDirectionalJet_spatialCoefficient F hF k j n]
  apply integral_congr_ae
  filter_upwards [unitRepresentative_projection_ae] with x hx
  dsimp only [unitCutoffJet]
  rw [hx, id_eq]

def unitSmoothEllipticImage (m : ℝ) (F : C(UnitTorus, ℂ))
    (hF : ContDiff ℝ ∞ (fun x => F (torusProjection4 1 x))) : UnitTorusL2 :=
  (m : ℂ) • torusInitialDataL2 F - ∑ j : Fin 4, unitCutoffJetL2 F hF j 2

private theorem unitSmoothEllipticImage_repr (m : ℝ) (F : C(UnitTorus, ℂ))
    (hF : ContDiff ℝ ∞ (fun x => F (torusProjection4 1 x))) (k : Grid 4) :
    (torusOperatorFourierBasis 1).repr (unitSmoothEllipticImage m F hF) k =
      ((m : ℂ) + (squareSum (periodicFrequency 1 k) : ℂ)) *
        (torusOperatorFourierBasis 1).repr (torusInitialDataL2 F) k := by
  simp only [unitSmoothEllipticImage, map_sub, map_smul, map_sum, lp.coeFn_add, lp.coeFn_sub,
    lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, unitCutoffJetL2_repr, lp.coeFn_sum,
    Finset.sum_apply]
  have h (j : Fin 4) :
      (Complex.I * (periodicFrequency 1 k j : ℂ)) ^ 2 = -((periodicFrequency 1 k j ^ 2 : ℝ) : ℂ) := by
    rw [mul_pow, Complex.I_sq, neg_one_mul, Complex.ofReal_pow]
  simp_rw [h, neg_mul, Finset.sum_neg_distrib, ← Finset.sum_mul, sub_neg_eq_add, add_mul, squareSum,
    Complex.ofReal_sum]

theorem bareGreen_unitSmoothEllipticImage (m : ℝ) (hm : 0 < m) (F : C(UnitTorus, ℂ))
    (hF : ContDiff ℝ ∞ (fun x => F (torusProjection4 1 x))) :
    bareGreen m hm (unitSmoothEllipticImage m F hF) = torusInitialDataL2 F := by
  let e := torusOperatorFourierBasis 1
  apply e.repr.injective
  ext k
  change e.repr (bareGreen m hm (unitSmoothEllipticImage m F hF)) k = _
  dsimp only [e, bareGreen]
  rw [torusFreeResolvent_repr, unitSmoothEllipticImage_repr, torusFreeResolventSymbol, ← mul_assoc]
  rw [inv_mul_cancel₀, one_mul]
  rw [← Complex.ofReal_add]
  exact_mod_cast (add_pos_of_pos_of_nonneg hm (Finset.sum_nonneg fun _ _ => sq_nonneg _)).ne'

theorem unitSmooth_mem_domain (F : C(UnitTorus, ℂ))
    (hF : ContDiff ℝ ∞ (fun x => F (torusProjection4 1 x))) :
    torusInitialDataL2 F ∈ UnitTorusDomain := by
  rw [← bareGreen_unitSmoothEllipticImage 1 zero_lt_one F hF]
  exact (bareGreen_isDomainInverse 1 zero_lt_one).inDomain _

theorem bareDomainOperator_unitSmooth (m : ℝ) (hm : 0 < m) (F : C(UnitTorus, ℂ))
    (hF : ContDiff ℝ ∞ (fun x => F (torusProjection4 1 x))) :
    bareDomainOperator m ⟨torusInitialDataL2 F,unitSmooth_mem_domain F hF⟩ =
      unitSmoothEllipticImage m F hF := by
  have h := (bareGreen_isDomainInverse m hm).apply_inverse (unitSmoothEllipticImage m F hF)
  rwa [show (⟨bareGreen m hm (unitSmoothEllipticImage m F hF),_⟩ : UnitTorusDomain) =
    ⟨torusInitialDataL2 F,unitSmooth_mem_domain F hF⟩ from
      Subtype.ext (bareGreen_unitSmoothEllipticImage m hm F hF)] at h

private def unitDerivativeGreenSymbol (j : Fin 4) (k : Grid 4) : ℂ :=
  Complex.I * (periodicFrequency 1 k j : ℂ) * torusFreeResolventSymbol 1 1 k

private theorem unitDerivativeGreenSymbol_norm_le (j : Fin 4) (k : Grid 4) :
    ‖unitDerivativeGreenSymbol j k‖ ≤ 1 := by
  have hAll : 0 ≤ squareSum (periodicFrequency 1 k) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hSingle : periodicFrequency 1 k j ^ 2 ≤ squareSum (periodicFrequency 1 k) :=
    Finset.single_le_sum (fun i _ => sq_nonneg (periodicFrequency 1 k i)) (Finset.mem_univ _)
  let r := periodicFrequency 1 k j
  have hR : |r| ≤ 1 + r ^ 2 := by
    nlinarith only [sq_nonneg (|r| - 1), sq_abs r, abs_nonneg r]
  have h : |r| ≤ 1 + squareSum (periodicFrequency 1 k) := hR.trans (add_le_add_left hSingle 1)
  have hOne : 0 < 1 + squareSum (periodicFrequency 1 k) := by positivity
  unfold unitDerivativeGreenSymbol torusFreeResolventSymbol
  rw [norm_mul, norm_mul, Complex.norm_I, one_mul, norm_inv, Complex.norm_real,
    ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real, Real.norm_of_nonneg hOne.le,
    Real.norm_eq_abs, ← div_eq_mul_inv]
  exact (div_le_one hOne).2 h

/-- First derivative of the mass-one free Green operator, bounded on L². -/
def unitDerivativeGreen (j : Fin 4) : UnitTorusOperator :=
  torusFourierMultiplier (unitDerivativeGreenSymbol j) zero_le_one (unitDerivativeGreenSymbol_norm_le j)

/-- First coordinate derivative on the common Fourier domain. -/
def unitDomainDerivative (j : Fin 4) (u : UnitTorusDomain) : UnitTorusL2 :=
  unitDerivativeGreen j (torusFreeGenerator 1 u)

theorem unitDomainDerivative_repr (j : Fin 4) (u : UnitTorusDomain) (k : Grid 4) :
    (torusOperatorFourierBasis 1).repr (unitDomainDerivative j u) k =
      (Complex.I * (periodicFrequency 1 k j : ℂ)) *
        (torusOperatorFourierBasis 1).repr (u : UnitTorusL2) k := by
  have hOne : 0 < 1 + squareSum (periodicFrequency 1 k) := by
    have h : 0 ≤ squareSum (periodicFrequency 1 k) := Finset.sum_nonneg fun _ _ => sq_nonneg _
    positivity
  have hDen : (1 + (squareSum (periodicFrequency 1 k) : ℂ)) ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add]
    exact_mod_cast hOne.ne'
  rw [unitDomainDerivative, unitDerivativeGreen, torusFourierMultiplier_repr, torusFreeGenerator_repr,
    unitDerivativeGreenSymbol, torusFreeResolventSymbol]
  field_simp [hDen]
  ring

theorem unitDomainDerivative_unitSmooth (F : C(UnitTorus, ℂ))
    (hF : ContDiff ℝ ∞ (fun x => F (torusProjection4 1 x))) (j : Fin 4) :
    unitDomainDerivative j ⟨torusInitialDataL2 F,unitSmooth_mem_domain F hF⟩ =
      unitCutoffJetL2 F hF j 1 := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [unitDomainDerivative_repr, unitCutoffJetL2_repr, pow_one]

/-- Bounded multiplication by the specified periodic coordinate jet. -/
def unitCutoffJetMultiplier (F : C(UnitTorus, ℂ))
    (hF : ContDiff ℝ ∞ (fun x => F (torusProjection4 1 x))) (j : Fin 4) (n : ℕ) :
    UnitTorusOperator :=
  boundedTorusMultiplication (measurable_unitCutoffJet F hF j n).aestronglyMeasurable
    (.of_forall (bounded_unitCutoffJet F hF j n).choose_spec)

theorem unitCutoffJetMultiplier_coe (F : C(UnitTorus, ℂ))
    (hF : ContDiff ℝ ∞ (fun x => F (torusProjection4 1 x))) (j : Fin 4) (n : ℕ)
    (u : UnitTorusL2) :
    ⇑(unitCutoffJetMultiplier F hF j n u) =ᵐ[(volume : Measure UnitTorus)]
      fun x => unitCutoffJet F j n x * u x :=
  boundedTorusMultiplication_coe _ _ u

private theorem unitSmooth_mul (χ F : C(UnitTorus, ℂ))
    (hχ : ContDiff ℝ ∞ (fun x => χ (torusProjection4 1 x)))
    (hF : ContDiff ℝ ∞ (fun x => F (torusProjection4 1 x))) :
    ContDiff ℝ ∞ (fun x => (χ * F) (torusProjection4 1 x)) := hχ.mul hF

private theorem unitCutoffJet_two_mul (χ F : C(UnitTorus, ℂ))
    (hχ : ContDiff ℝ ∞ (fun x => χ (torusProjection4 1 x)))
    (hF : ContDiff ℝ ∞ (fun x => F (torusProjection4 1 x))) (j : Fin 4) (x : UnitTorus) :
    unitCutoffJet (χ * F) j 2 x =
      χ x * unitCutoffJet F j 2 x + 2 * unitCutoffJet χ j 1 x * unitCutoffJet F j 1 x +
        unitCutoffJet χ j 2 x * F x := by
  let d : Coordinates 4 := Pi.single j (1 : ℝ)
  let a := fun x => χ (torusProjection4 1 x)
  let b := fun x => F (torusProjection4 1 x)
  let a₁ := smoothDirectionalJet d a 1
  let b₁ := smoothDirectionalJet d b 1
  let y := torusRepresentative4 1 x
  have ha₁ := smoothDirectionalJet_contDiff d hχ 1
  have hb₁ := smoothDirectionalJet_contDiff d hF 1
  have hFirst : smoothDirectionalJet d (fun x => a x * b x) 1 =
      fun x => a x * b₁ x + b x * a₁ x := by
    funext z
    rw [show smoothDirectionalJet d (fun x => a x * b x) 1 z =
      fderiv ℝ (fun x => a x * b x) z d from rfl,
      fderiv_mul (hχ.differentiable (by simp) z) (hF.differentiable (by simp) z)]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    rfl
  have hSecond :
      smoothDirectionalJet d (fun x => a x * b x) 2 y =
        a y * smoothDirectionalJet d b 2 y + 2 * a₁ y * b₁ y +
          smoothDirectionalJet d a 2 y * b y := by
    change fderiv ℝ (smoothDirectionalJet d (fun x => a x * b x) 1) y d = _
    rw [hFirst, fderiv_add (hχ.differentiable (by simp) y |>.mul (hb₁.differentiable (by simp) y))
      (hF.differentiable (by simp) y |>.mul (ha₁.differentiable (by simp) y)),
      fderiv_mul (hχ.differentiable (by simp) y) (hb₁.differentiable (by simp) y),
      fderiv_mul (hF.differentiable (by simp) y) (ha₁.differentiable (by simp) y)]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    change a y * smoothDirectionalJet d b 2 y + b₁ y * a₁ y +
      (b y * smoothDirectionalJet d a 2 y + a₁ y * b₁ y) = _
    ring
  simpa only [a, b, d, a₁, b₁, y, torusProjection4_representative, unitCutoffJet] using hSecond

private theorem unitSmoothDataL2_mul (χ F : C(UnitTorus, ℂ)) :
    torusInitialDataL2 (χ * F) = torusMultiplication χ (torusInitialDataL2 F) := by
  apply Lp.ext
  filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) (volume : Measure UnitTorus) (χ * F),
    ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) (volume : Measure UnitTorus) F,
    torusMultiplication_coe χ (torusInitialDataL2 F)] with x hx hf hm
  exact hx.trans (hm.trans (congrArg (χ x * ·) hf)).symm

private theorem unitCutoffJetL2_two_mul (χ F : C(UnitTorus, ℂ))
    (hχ : ContDiff ℝ ∞ (fun x => χ (torusProjection4 1 x)))
    (hF : ContDiff ℝ ∞ (fun x => F (torusProjection4 1 x))) (j : Fin 4) :
    unitCutoffJetL2 (χ * F) (unitSmooth_mul χ F hχ hF) j 2 =
      torusMultiplication χ (unitCutoffJetL2 F hF j 2) +
        (2 : ℂ) • unitCutoffJetMultiplier χ hχ j 1 (unitCutoffJetL2 F hF j 1) +
        unitCutoffJetMultiplier χ hχ j 2 (torusInitialDataL2 F) := by
  let f₂ := unitCutoffJetL2 F hF j 2
  let f₁ := unitCutoffJetL2 F hF j 1
  let f := torusInitialDataL2 F
  let a := torusMultiplication χ f₂
  let b := unitCutoffJetMultiplier χ hχ j 1 f₁
  let c := unitCutoffJetMultiplier χ hχ j 2 f
  change unitCutoffJetL2 (χ * F) (unitSmooth_mul χ F hχ hF) j 2 = a + (2 : ℂ) • b + c
  apply Lp.ext
  filter_upwards [unitCutoffJetL2_coe (χ * F) (unitSmooth_mul χ F hχ hF) j 2,
    unitCutoffJetL2_coe F hF j 2, unitCutoffJetL2_coe F hF j 1,
    ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) (volume : Measure UnitTorus) F,
    torusMultiplication_coe χ f₂, unitCutoffJetMultiplier_coe χ hχ j 1 f₁,
    unitCutoffJetMultiplier_coe χ hχ j 2 f, Lp.coeFn_add (a + (2 : ℂ) • b) c,
    Lp.coeFn_add a ((2 : ℂ) • b), Lp.coeFn_smul (2 : ℂ) b]
    with x hχF hF₂ hF₁ hF₀ ha hb hc hsum hs h2
  change f x = F x at hF₀
  rw [hχF, hsum, Pi.add_apply, hs, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul,
    ha, hb, hc, hF₂, hF₁, hF₀, unitCutoffJet_two_mul χ F hχ hF, mul_assoc]

/-- Product rule for the physical Fourier Laplacian on smooth functions. -/
theorem unitSmoothEllipticImage_mul (m : ℝ) (χ F : C(UnitTorus, ℂ))
    (hχ : ContDiff ℝ ∞ (fun x => χ (torusProjection4 1 x)))
    (hF : ContDiff ℝ ∞ (fun x => F (torusProjection4 1 x))) :
    unitSmoothEllipticImage m (χ * F) (unitSmooth_mul χ F hχ hF) =
      torusMultiplication χ (unitSmoothEllipticImage m F hF) -
        ∑ j : Fin 4,
          ((2 : ℂ) • unitCutoffJetMultiplier χ hχ j 1 (unitCutoffJetL2 F hF j 1) +
            unitCutoffJetMultiplier χ hχ j 2 (torusInitialDataL2 F)) := by
  simp_rw [unitSmoothEllipticImage, unitSmoothDataL2_mul, map_sub, map_smul, map_sum,
    unitCutoffJetL2_two_mul χ F hχ hF, add_assoc, Finset.sum_add_distrib]
  abel

private def unitSmoothMode (k : Grid 4) : C(UnitTorus, ℂ) :=
  ⟨torusOperatorModeFn 1 k, torusSmoothMode_continuous k⟩

private theorem unitSmoothMode_contDiff (k : Grid 4) :
    ContDiff ℝ ∞ (fun x => unitSmoothMode k (torusProjection4 1 x)) := by
  simp only [unitSmoothMode, ContinuousMap.coe_mk, torusOperatorModeFn, torusProjection4,
    fourier_coe_apply, Complex.ofReal_one, div_one]
  apply contDiff_const.mul
  apply contDiff_prod
  intro j _
  exact Complex.contDiff_exp.comp (contDiff_const.mul
    (Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ j)))

private theorem unitSmoothDataL2_mode_smul (c : ℂ) (k : Grid 4) :
    torusInitialDataL2 (c • unitSmoothMode k) = c • torusOperatorMode 1 k := by
  have hMode : torusInitialDataL2 (unitSmoothMode k) = torusOperatorMode 1 k := by
    apply Lp.ext
    filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) (volume : Measure UnitTorus) (unitSmoothMode k),
      torusOperatorMode_coe (L := 1) k] with x hx hy
    exact hx.trans hy.symm
  rw [torusInitialDataL2, map_smul]
  exact congrArg (c • ·) hMode

private def unitCutoffTransformedSource (χ : C(UnitTorus, ℂ))
    (hχ : ContDiff ℝ ∞ (fun x => χ (torusProjection4 1 x))) : UnitTorusOperator :=
  torusMultiplication χ - ∑ j : Fin 4,
    ((2 : ℂ) • (unitCutoffJetMultiplier χ hχ j 1 * unitDerivativeGreen j) +
      unitCutoffJetMultiplier χ hχ j 2 * bareGreen 1 zero_lt_one)

private theorem unitCutoffTransformedSource_apply (χ : C(UnitTorus, ℂ))
    (hχ : ContDiff ℝ ∞ (fun x => χ (torusProjection4 1 x))) (f : UnitTorusL2) :
    unitCutoffTransformedSource χ hχ f = torusMultiplication χ f -
      ∑ j : Fin 4, ((2 : ℂ) • unitCutoffJetMultiplier χ hχ j 1 (unitDerivativeGreen j f) +
        unitCutoffJetMultiplier χ hχ j 2 (bareGreen 1 zero_lt_one f)) := by
  simp only [unitCutoffTransformedSource, ContinuousLinearMap.sub_apply, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.mul_apply]

private theorem bareGreen_unitCutoffTransformedSource_mode (χ : C(UnitTorus, ℂ))
    (hχ : ContDiff ℝ ∞ (fun x => χ (torusProjection4 1 x))) (k : Grid 4) :
    bareGreen 1 zero_lt_one (unitCutoffTransformedSource χ hχ (torusOperatorMode 1 k)) =
      torusMultiplication χ (bareGreen 1 zero_lt_one (torusOperatorMode 1 k)) := by
  let G := bareGreen 1 zero_lt_one
  let v := torusOperatorMode 1 k
  let F := torusFreeResolventSymbol 1 1 k • unitSmoothMode k
  have hF : ContDiff ℝ ∞ (fun x => F (torusProjection4 1 x)) := by
    dsimp only [F]
    exact ContDiff.const_smul (torusFreeResolventSymbol 1 1 k) (unitSmoothMode_contDiff k)
  have hGF : G v = torusInitialDataL2 F := by
    dsimp only [G, v, F, bareGreen]
    rw [torusFreeResolvent_mode, unitSmoothDataL2_mode_smul]
    rfl
  let u : UnitTorusDomain := ⟨torusInitialDataL2 F,unitSmooth_mem_domain F hF⟩
  have hU : (⟨G v,(bareGreen_isDomainInverse 1 zero_lt_one).inDomain v⟩ : UnitTorusDomain) = u :=
    Subtype.ext hGF
  have hOp : bareDomainOperator 1 u = v := by
    rw [← hU]
    exact (bareGreen_isDomainInverse 1 zero_lt_one).apply_inverse v
  have hSmooth : unitSmoothEllipticImage 1 F hF = v :=
    (bareDomainOperator_unitSmooth 1 zero_lt_one F hF).symm.trans hOp
  have hGrad (j : Fin 4) : unitDerivativeGreen j v = unitCutoffJetL2 F hF j 1 := by
    rw [← unitDomainDerivative_unitSmooth F hF j, unitDomainDerivative]
    change unitDerivativeGreen j v = unitDerivativeGreen j (torusFreeGenerator 1 u)
    have hGen : torusFreeGenerator 1 u = v := by simpa [bareDomainOperator] using hOp
    rw [hGen]
  change bareGreen 1 zero_lt_one (unitCutoffTransformedSource χ hχ v) = torusMultiplication χ (G v)
  rw [unitCutoffTransformedSource_apply, hGF]
  simp_rw [hGrad]
  rw [← hSmooth, ← unitSmoothEllipticImage_mul 1 χ F hχ hF,
    bareGreen_unitSmoothEllipticImage, unitSmoothDataL2_mul]

private theorem bareGreen_unitCutoffTransformedSource (χ : C(UnitTorus, ℂ))
    (hχ : ContDiff ℝ ∞ (fun x => χ (torusProjection4 1 x))) (f : UnitTorusL2) :
    bareGreen 1 zero_lt_one (unitCutoffTransformedSource χ hχ f) =
      torusMultiplication χ (bareGreen 1 zero_lt_one f) := by
  let e := torusOperatorFourierBasis 1
  let G := bareGreen 1 zero_lt_one
  have h₁ := ((e.hasSum_repr f).mapL (unitCutoffTransformedSource χ hχ)).mapL G
  have h₂ := ((e.hasSum_repr f).mapL G).mapL (torusMultiplication χ)
  apply HasSum.unique h₁
  convert h₂ using 1
  ext k : 1
  change G (unitCutoffTransformedSource χ hχ (e.repr f k • e k)) =
    torusMultiplication χ (G (e.repr f k • e k))
  simp only [map_smul]
  rw [show e k = torusOperatorMode 1 k from torusOperatorFourierBasis_apply k,
    show G (unitCutoffTransformedSource χ hχ (torusOperatorMode 1 k)) =
      torusMultiplication χ (G (torusOperatorMode 1 k)) from
      bareGreen_unitCutoffTransformedSource_mode χ hχ k]

/-- Every smooth cutoff preserves the actual Fourier domain. -/
theorem torusMultiplication_smooth_in_domain (χ : C(UnitTorus, ℂ))
    (hχ : ContDiff ℝ ∞ (fun x => χ (torusProjection4 1 x))) (u : UnitTorusDomain) :
    torusMultiplication χ (u : UnitTorusL2) ∈ UnitTorusDomain := by
  let G := bareGreen 1 zero_lt_one
  let f := bareDomainOperator 1 u
  have hG : G f = (u : UnitTorusL2) := (bareGreen_isDomainInverse 1 zero_lt_one).inverse_apply u
  rw [← hG, ← bareGreen_unitCutoffTransformedSource χ hχ f]
  exact (bareGreen_isDomainInverse 1 zero_lt_one).inDomain _

/-- Smooth multiplication as a map on the common Fourier domain. -/
def unitDomainCutoff (χ : C(UnitTorus, ℂ))
    (hχ : ContDiff ℝ ∞ (fun x => χ (torusProjection4 1 x))) :
    UnitTorusDomain →ₗ[ℂ] UnitTorusDomain :=
  ((torusMultiplication χ).toLinearMap.comp (torusFreeDomain 1).subtype).codRestrict
    (torusFreeDomain 1) (torusMultiplication_smooth_in_domain χ hχ)

theorem unitDomainCutoff_coe (χ : C(UnitTorus, ℂ))
    (hχ : ContDiff ℝ ∞ (fun x => χ (torusProjection4 1 x))) (u : UnitTorusDomain) :
    (unitDomainCutoff χ hχ u : UnitTorusL2) = torusMultiplication χ (u : UnitTorusL2) :=
  rfl

theorem torusFreeGenerator_unitDomainCutoff (χ : C(UnitTorus, ℂ))
    (hχ : ContDiff ℝ ∞ (fun x => χ (torusProjection4 1 x))) (u : UnitTorusDomain) :
    torusFreeGenerator 1 (unitDomainCutoff χ hχ u) =
      torusMultiplication χ (torusFreeGenerator 1 u) -
        ∑ j : Fin 4,
          ((2 : ℂ) • unitCutoffJetMultiplier χ hχ j 1 (unitDomainDerivative j u) +
            unitCutoffJetMultiplier χ hχ j 2 (u : UnitTorusL2)) := by
  let G := bareGreen 1 zero_lt_one
  let f := bareDomainOperator 1 u
  let w := unitCutoffTransformedSource χ hχ f
  have hG := (bareGreen_isDomainInverse 1 zero_lt_one).inverse_apply u
  have hG1 : G w = (unitDomainCutoff χ hχ u : UnitTorusL2) := by
    rw [show G w = torusMultiplication χ (G f) from
      bareGreen_unitCutoffTransformedSource χ hχ f, unitDomainCutoff_coe]
    exact congrArg (torusMultiplication χ) hG
  have hCut : (⟨G w,(bareGreen_isDomainInverse 1 zero_lt_one).inDomain w⟩ : UnitTorusDomain) =
      unitDomainCutoff χ hχ u :=
    Subtype.ext hG1
  have hOp := (bareGreen_isDomainInverse 1 zero_lt_one).apply_inverse w
  rw [hCut] at hOp
  have hOp1 : torusFreeGenerator 1 (unitDomainCutoff χ hχ u) = w := by
    simpa [bareDomainOperator] using hOp
  have hf : f = torusFreeGenerator 1 u := by simp [f, bareDomainOperator]
  rw [hOp1, show w = unitCutoffTransformedSource χ hχ f from rfl, unitCutoffTransformedSource_apply,
    hG, hf]
  rfl

/-- Differential product rule on the full common Fourier domain. -/
theorem bareDomainOperator_unitDomainCutoff (m : ℝ) (χ : C(UnitTorus, ℂ))
    (hχ : ContDiff ℝ ∞ (fun x => χ (torusProjection4 1 x))) (u : UnitTorusDomain) :
    bareDomainOperator m (unitDomainCutoff χ hχ u) =
      torusMultiplication χ (bareDomainOperator m u) -
        ∑ j : Fin 4,
          ((2 : ℂ) • unitCutoffJetMultiplier χ hχ j 1 (unitDomainDerivative j u) +
            unitCutoffJetMultiplier χ hχ j 2 (u : UnitTorusL2)) := by
  simp only [bareDomainOperator, LinearMap.add_apply, LinearMap.smul_apply, Submodule.subtype_apply,
    torusFreeGenerator_unitDomainCutoff, unitDomainCutoff_coe, map_add, map_smul]
  abel

private theorem unitCutoffJet_one_mul (χ F : C(UnitTorus, ℂ))
    (hχ : ContDiff ℝ ∞ (fun x => χ (torusProjection4 1 x)))
    (hF : ContDiff ℝ ∞ (fun x => F (torusProjection4 1 x))) (j : Fin 4) (x : UnitTorus) :
    unitCutoffJet (χ * F) j 1 x =
      χ x * unitCutoffJet F j 1 x + F x * unitCutoffJet χ j 1 x := by
  let d : Coordinates 4 := Pi.single j (1 : ℝ)
  let y := torusRepresentative4 1 x
  change fderiv ℝ (fun z => χ (torusProjection4 1 z) * F (torusProjection4 1 z)) y d = _
  rw [fderiv_mul (hχ.differentiable (by simp) y) (hF.differentiable (by simp) y)]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, y,
    torusProjection4_representative]
  rfl

private theorem unitCutoffJetL2_one_mul (χ F : C(UnitTorus, ℂ))
    (hχ : ContDiff ℝ ∞ (fun x => χ (torusProjection4 1 x)))
    (hF : ContDiff ℝ ∞ (fun x => F (torusProjection4 1 x))) (j : Fin 4) :
    unitCutoffJetL2 (χ * F) (unitSmooth_mul χ F hχ hF) j 1 =
      torusMultiplication χ (unitCutoffJetL2 F hF j 1) +
        unitCutoffJetMultiplier χ hχ j 1 (torusInitialDataL2 F) := by
  let a := torusMultiplication χ (unitCutoffJetL2 F hF j 1)
  let b := unitCutoffJetMultiplier χ hχ j 1 (torusInitialDataL2 F)
  apply Lp.ext
  filter_upwards [unitCutoffJetL2_coe (χ * F) (unitSmooth_mul χ F hχ hF) j 1,
    torusMultiplication_coe χ (unitCutoffJetL2 F hF j 1), unitCutoffJetL2_coe F hF j 1,
    unitCutoffJetMultiplier_coe χ hχ j 1 (torusInitialDataL2 F),
    ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) (volume : Measure UnitTorus) F,
    Lp.coeFn_add a b] with x hχF ha hf₁ hb hf hs
  change torusInitialDataL2 F x = F x at hf
  change _ = (a + b : UnitTorusL2) x
  rw [hχF, hs, Pi.add_apply, ha, hb, hf₁, hf, unitCutoffJet_one_mul χ F hχ hF]
  ring

private theorem unitDerivativeGreen_unitSmoothEllipticImage (F : C(UnitTorus, ℂ))
    (hF : ContDiff ℝ ∞ (fun x => F (torusProjection4 1 x))) (j : Fin 4) :
    unitDerivativeGreen j (unitSmoothEllipticImage 1 F hF) = unitCutoffJetL2 F hF j 1 := by
  rw [← unitDomainDerivative_unitSmooth F hF j, unitDomainDerivative]
  have h := bareDomainOperator_unitSmooth 1 zero_lt_one F hF
  rw [show torusFreeGenerator 1 ⟨torusInitialDataL2 F,unitSmooth_mem_domain F hF⟩ =
    unitSmoothEllipticImage 1 F hF by simpa [bareDomainOperator] using h]

private theorem unitDerivativeGreen_unitCutoffTransformedSource
    (χ : C(UnitTorus, ℂ)) (hχ : ContDiff ℝ ∞ (fun x => χ (torusProjection4 1 x)))
    (j : Fin 4) (f : UnitTorusL2) :
    unitDerivativeGreen j (unitCutoffTransformedSource χ hχ f) =
      torusMultiplication χ (unitDerivativeGreen j f) +
        unitCutoffJetMultiplier χ hχ j 1 (bareGreen 1 zero_lt_one f) := by
  let e := torusOperatorFourierBasis 1
  let G := bareGreen 1 zero_lt_one
  let S := unitCutoffTransformedSource χ hχ
  let L : UnitTorusOperator :=
    torusMultiplication χ * unitDerivativeGreen j + unitCutoffJetMultiplier χ hχ j 1 * G
  have h₁ := ((e.hasSum_repr f).mapL S).mapL (unitDerivativeGreen j)
  have h₂ := (e.hasSum_repr f).mapL L
  apply HasSum.unique h₁
  change HasSum _ (L f)
  convert h₂ using 1
  ext k : 1
  change unitDerivativeGreen j (S (e.repr f k • e k)) = L (e.repr f k • e k)
  simp only [map_smul]
  congr 1
  rw [show e k = torusOperatorMode 1 k from torusOperatorFourierBasis_apply k]
  let v := torusOperatorMode 1 k
  let F := torusFreeResolventSymbol 1 1 k • unitSmoothMode k
  have hF : ContDiff ℝ ∞ (fun x => F (torusProjection4 1 x)) :=
    ContDiff.const_smul (torusFreeResolventSymbol 1 1 k) (unitSmoothMode_contDiff k)
  have hGF : G v = torusInitialDataL2 F := by
    dsimp only [G, v, F, bareGreen]
    rw [torusFreeResolvent_mode, unitSmoothDataL2_mode_smul]
    rfl
  have hFv : unitSmoothEllipticImage 1 F hF = v := by
    apply (torusFreeResolvent_injective (L := 1) (1 : ℂ) (by simp))
    change G (unitSmoothEllipticImage 1 F hF) = G v
    rw [show G (unitSmoothEllipticImage 1 F hF) = torusInitialDataL2 F from
      bareGreen_unitSmoothEllipticImage 1 zero_lt_one F hF, hGF]
  have hSv : S v = unitSmoothEllipticImage 1 (χ * F) (unitSmooth_mul χ F hχ hF) := by
    change unitCutoffTransformedSource χ hχ v = _
    rw [unitCutoffTransformedSource_apply, unitSmoothEllipticImage_mul 1 χ F hχ hF, hFv, ← hGF]
    simp_rw [← unitDerivativeGreen_unitSmoothEllipticImage F hF, hFv]
    rfl
  change unitDerivativeGreen j (S v) = torusMultiplication χ (unitDerivativeGreen j v) +
    unitCutoffJetMultiplier χ hχ j 1 (G v)
  rw [hSv, unitDerivativeGreen_unitSmoothEllipticImage, unitCutoffJetL2_one_mul, hGF, ← hFv,
    unitDerivativeGreen_unitSmoothEllipticImage]

/-- First derivative product rule on the full common Fourier domain. -/
theorem unitDomainDerivative_unitDomainCutoff (χ : C(UnitTorus, ℂ))
    (hχ : ContDiff ℝ ∞ (fun x => χ (torusProjection4 1 x))) (j : Fin 4) (u : UnitTorusDomain) :
    unitDomainDerivative j (unitDomainCutoff χ hχ u) =
      torusMultiplication χ (unitDomainDerivative j u) +
        unitCutoffJetMultiplier χ hχ j 1 (u : UnitTorusL2) := by
  let f := torusFreeGenerator 1 u
  have hf : bareDomainOperator 1 u = f := by simp [f, bareDomainOperator]
  have hG : bareGreen 1 zero_lt_one f = (u : UnitTorusL2) :=
    hf ▸ (bareGreen_isDomainInverse 1 zero_lt_one).inverse_apply u
  have hCut : torusFreeGenerator 1 (unitDomainCutoff χ hχ u) = unitCutoffTransformedSource χ hχ f := by
    rw [torusFreeGenerator_unitDomainCutoff χ hχ u, unitCutoffTransformedSource_apply, hG]
    rfl
  rw [unitDomainDerivative, hCut, unitDerivativeGreen_unitCutoffTransformedSource, hG]
  rfl

private theorem unitCutoffJetMultiplier_square_one (χ : C(UnitTorus, ℂ))
    (hχ : ContDiff ℝ ∞ (fun x => χ (torusProjection4 1 x))) (j : Fin 4) :
    unitCutoffJetMultiplier (χ * χ) (unitSmooth_mul χ χ hχ hχ) j 1 =
      (2 : ℂ) • (torusMultiplication χ * unitCutoffJetMultiplier χ hχ j 1) := by
  ext f : 1
  rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.mul_apply]
  apply Lp.ext
  let w := unitCutoffJetMultiplier χ hχ j 1 f
  let u := torusMultiplication χ w
  filter_upwards [unitCutoffJetMultiplier_coe (χ * χ) (unitSmooth_mul χ χ hχ hχ) j 1 f,
    unitCutoffJetMultiplier_coe χ hχ j 1 f, torusMultiplication_coe χ w, Lp.coeFn_smul (2 : ℂ) u]
    with x hχ₂ hχ₁ hu h₂
  change _ = ((2 : ℂ) • u : UnitTorusL2) x
  rw [hχ₂, h₂, Pi.smul_apply, smul_eq_mul, hu, hχ₁, unitCutoffJet_one_mul χ χ hχ hχ]
  ring

private theorem unitCutoffJetMultiplier_square_two (χ : C(UnitTorus, ℂ))
    (hχ : ContDiff ℝ ∞ (fun x => χ (torusProjection4 1 x))) (j : Fin 4) :
    unitCutoffJetMultiplier (χ * χ) (unitSmooth_mul χ χ hχ hχ) j 2 =
      (2 : ℂ) • (torusMultiplication χ * unitCutoffJetMultiplier χ hχ j 2 +
        unitCutoffJetMultiplier χ hχ j 1 * unitCutoffJetMultiplier χ hχ j 1) := by
  ext f : 1
  rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply]
  apply Lp.ext
  let u := unitCutoffJetMultiplier χ hχ j 1 f
  let w := unitCutoffJetMultiplier χ hχ j 2 f
  let a := torusMultiplication χ w
  let b := unitCutoffJetMultiplier χ hχ j 1 u
  filter_upwards [unitCutoffJetMultiplier_coe (χ * χ) (unitSmooth_mul χ χ hχ hχ) j 2 f,
    unitCutoffJetMultiplier_coe χ hχ j 1 f, unitCutoffJetMultiplier_coe χ hχ j 2 f,
    torusMultiplication_coe χ w, unitCutoffJetMultiplier_coe χ hχ j 1 u,
    Lp.coeFn_add a b, Lp.coeFn_smul (2 : ℂ) (a + b)]
    with x hχ₂ hχ₁ hχw ha hb hsum h₂
  change _ = ((2 : ℂ) • (a + b) : UnitTorusL2) x
  rw [hχ₂, h₂, Pi.smul_apply, smul_eq_mul, hsum, Pi.add_apply, ha, hb, hχ₁, hχw,
    unitCutoffJet_two_mul χ χ hχ hχ]
  ring

/-- Locality of the Fourier generator, in the form of its double
commutator with a smooth cutoff. The potential and mass commute with the
cutoff and play no role in the right-hand side. -/
theorem bareDomainOperator_cutoff_double_commutator (m : ℝ) (χ : C(UnitTorus, ℂ))
    (hχ : ContDiff ℝ ∞ (fun x => χ (torusProjection4 1 x))) (u : UnitTorusDomain) :
    let M := torusMultiplication χ
    let e := unitDomainCutoff χ hχ
    bareDomainOperator m (e (e u)) - (M (bareDomainOperator m (e u)) +
        M (bareDomainOperator m (e u))) + M (M (bareDomainOperator m u)) =
      -(2 : ℂ) • ∑ j : Fin 4,
        unitCutoffJetMultiplier χ hχ j 1 (unitCutoffJetMultiplier χ hχ j 1 (u : UnitTorusL2)) := by
  dsimp only
  let M := torusMultiplication χ
  let e := unitDomainCutoff χ hχ
  have hE : e (e u) = unitDomainCutoff (χ * χ) (unitSmooth_mul χ χ hχ hχ) u := by
    apply Subtype.ext
    change (e (e u) : UnitTorusL2) = _
    dsimp only [e]
    rw [unitDomainCutoff_coe, unitDomainCutoff_coe, unitDomainCutoff_coe, ← torusMultiplication_mul_eq]
    rfl
  change bareDomainOperator m (e (e u)) - (M (bareDomainOperator m (e u)) +
    M (bareDomainOperator m (e u))) + M (M (bareDomainOperator m u)) = _
  rw [hE, bareDomainOperator_unitDomainCutoff m (χ * χ) (unitSmooth_mul χ χ hχ hχ),
    bareDomainOperator_unitDomainCutoff m χ hχ u]
  simp only [unitCutoffJetMultiplier_square_one χ hχ, unitCutoffJetMultiplier_square_two χ hχ,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.mul_apply,
    ← torusMultiplication_mul_eq, map_sub, map_sum, map_smul, map_add]
  have hSum :
      (∑ j : Fin 4,
        ((2 : ℂ) • ((2 : ℂ) • M (unitCutoffJetMultiplier χ hχ j 1 (unitDomainDerivative j u))) +
          (2 : ℂ) • (M (unitCutoffJetMultiplier χ hχ j 2 (u : UnitTorusL2)) +
            unitCutoffJetMultiplier χ hχ j 1 (unitCutoffJetMultiplier χ hχ j 1 (u : UnitTorusL2))))) =
        (2 : ℂ) • (∑ j : Fin 4,
          ((2 : ℂ) • M (unitCutoffJetMultiplier χ hχ j 1 (unitDomainDerivative j u)) +
            M (unitCutoffJetMultiplier χ hχ j 2 (u : UnitTorusL2)))) +
        (2 : ℂ) • (∑ j : Fin 4,
          unitCutoffJetMultiplier χ hχ j 1 (unitCutoffJetMultiplier χ hχ j 1 (u : UnitTorusL2))) := by
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    module
  change M (M (bareDomainOperator m u)) - _ - (_ + _) + M (M (bareDomainOperator m u)) = _
  rw [hSum]
  module

theorem unitCutoffJet_real (χ : C(UnitTorus, ℂ))
    (hχ : ContDiff ℝ ∞ (fun x => χ (torusProjection4 1 x)))
    (hReal : ∀ x, conj (χ x) = χ x) (j : Fin 4) (n : ℕ) (z : UnitTorus) :
    conj (unitCutoffJet χ j n z) = unitCutoffJet χ j n z := by
  let d : Coordinates 4 := Pi.single j (1 : ℝ)
  let F : Coordinates 4 → ℂ := fun x => χ (torusProjection4 1 x)
  have hAll (n : ℕ) (x : Coordinates 4) :
      conj (smoothDirectionalJet d F n x) = smoothDirectionalJet d F n x := by
    induction n generalizing x with
    | zero => exact hReal (torusProjection4 1 x)
    | succ n ih =>
      let J := smoothDirectionalJet d F n
      let C : ℂ →L[ℝ] ℂ := Complex.conjCLE
      have hDiff := ((smoothDirectionalJet_contDiff d hχ n).differentiable (by simp) x).hasFDerivAt
      have hDer := (C.hasFDerivAt.comp x hDiff).fderiv
      have hFun : C ∘ J = J := funext ih
      change fderiv ℝ (C ∘ J) x = C.comp (fderiv ℝ J x) at hDer
      rw [hFun] at hDer
      exact (congrArg (fun T : Coordinates 4 →L[ℝ] ℂ => T d) hDer).symm
  exact hAll n _

theorem unitCutoffJetMultiplier_inner_symmetric (χ : C(UnitTorus, ℂ))
    (hχ : ContDiff ℝ ∞ (fun x => χ (torusProjection4 1 x)))
    (hReal : ∀ x, conj (χ x) = χ x) (j : Fin 4) (n : ℕ) (u v : UnitTorusL2) :
    ⟪unitCutoffJetMultiplier χ hχ j n u,v⟫_ℂ = ⟪u,unitCutoffJetMultiplier χ hχ j n v⟫_ℂ :=
  boundedTorusMultiplication_inner_symmetric _ _ (.of_forall (unitCutoffJet_real χ hχ hReal j n)) u v

theorem norm_unitCutoffJetMultiplier_apply_le (χ : C(UnitTorus, ℂ))
    (hχ : ContDiff ℝ ∞ (fun x => χ (torusProjection4 1 x)))
    (d : C(UnitTorus, ℝ)) {K : ℝ} (j : Fin 4) (n : ℕ)
    (hWeight : ∀ x, ‖unitCutoffJet χ j n x‖ ≤ K * Real.sqrt (d x)) (u : UnitTorusL2) :
    ‖unitCutoffJetMultiplier χ hχ j n u‖ ≤ K * ‖dampingSquareRoot d u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [unitCutoffJetMultiplier_coe χ hχ j n u, dampingSquareRoot_coe d u] with x hx hd
  rw [hx, hd, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hWeight x) (norm_nonneg _)

/-- Quantitative localization error, controlled by the norm in the
region supporting the cutoff derivatives. -/
theorem bareDomainOperator_cutoff_double_commutator_error_le
    (m : ℝ) (χ : C(UnitTorus, ℂ)) (hχ : ContDiff ℝ ∞ (fun x => χ (torusProjection4 1 x)))
    (hReal : ∀ x, conj (χ x) = χ x) (d : C(UnitTorus, ℝ)) {K : ℝ} (_hK : 0 ≤ K)
    (hWeight : ∀ j x, ‖unitCutoffJet χ j 1 x‖ ≤ K * Real.sqrt (d x)) (u : UnitTorusDomain) :
    let M := torusMultiplication χ
    let e := unitDomainCutoff χ hχ;
    -(⟪(u : UnitTorusL2),bareDomainOperator m (e (e u)) - (M (bareDomainOperator m (e u)) +
        M (bareDomainOperator m (e u))) + M (M (bareDomainOperator m u))⟫_ℂ).re / 2 ≤
      (4 * K ^ 2) * ‖dampingSquareRoot d (u : UnitTorusL2)‖ ^ 2 := by
  dsimp only
  rw [bareDomainOperator_cutoff_double_commutator]
  have hQ (j : Fin 4) :
      ⟪(u : UnitTorusL2),
        unitCutoffJetMultiplier χ hχ j 1 (unitCutoffJetMultiplier χ hχ j 1 (u : UnitTorusL2))⟫_ℂ =
      ((‖unitCutoffJetMultiplier χ hχ j 1 (u : UnitTorusL2)‖ ^ 2 : ℝ) : ℂ) := by
    rw [← unitCutoffJetMultiplier_inner_symmetric χ hχ hReal]
    change ⟪_,_⟫_ℂ = RCLike.ofReal _
    rw [inner_self_eq_norm_sq_to_K]
    exact (Complex.ofReal_pow _ 2).symm
  simp_rw [inner_smul_right, inner_sum, hQ, ← Complex.ofReal_sum]
  have hRe (r : ℝ) : -((-(2 : ℂ) * (r : ℂ)).re) / 2 = r := by
    norm_num [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im]
  rw [hRe]
  calc
    _ ≤ ∑ j : Fin 4, (K * ‖dampingSquareRoot d (u : UnitTorusL2)‖) ^ 2 := by
      exact Finset.sum_le_sum fun j _ =>
        pow_le_pow_left₀ (norm_nonneg _) (norm_unitCutoffJetMultiplier_apply_le χ hχ d j 1 (hWeight j) _) 2
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, mul_pow, mul_assoc]

/-- The double commutator is unchanged after adding a bounded
multiplication potential. -/
theorem boundedPerturbedDomainOperator_cutoff_double_commutator
    (m : ℝ) (V : UnitTorusOperator) (χ : C(UnitTorus, ℂ))
    (hχ : ContDiff ℝ ∞ (fun x => χ (torusProjection4 1 x)))
    (hComm : ∀ x, V (torusMultiplication χ x) = torusMultiplication χ (V x))
    (u : UnitTorusDomain) :
    let M := torusMultiplication χ
    let e := unitDomainCutoff χ hχ
    let A := boundedPerturbedDomainOperator m V
    A (e (e u)) - (M (A (e u)) + M (A (e u))) + M (M (A u)) =
      bareDomainOperator m (e (e u)) -
        (M (bareDomainOperator m (e u)) + M (bareDomainOperator m (e u))) +
          M (M (bareDomainOperator m u)) := by
  simp only [boundedPerturbedDomainOperator_apply, unitDomainCutoff_coe, hComm, map_add]
  abel

end FixedMass
