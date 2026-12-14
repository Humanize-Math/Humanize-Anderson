import FixedMass.DistributionTorus
import FixedMass.PhysicalInverse

/-!
# Distribution-valued white noise and resolvent probes on the unit torus

The versions are constructed from their actual mode pairings. Their Borel
measurability and the polynomial growth of the two Gaussian fields follow
from the mode estimates.
-/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace Topology

noncomputable section

namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private theorem whiteNoise_square (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (f : RealTorusL2) :
    Integrable (fun ω ↦ W.evaluate f ω ^ 2) P ∧
      (∫ ω, W.evaluate f ω ^ 2 ∂P) = ‖f‖ ^ 2 := by
  refine ⟨?_, ?_⟩
  · simpa [sq_abs] using W.integrable_even_abs f 1
  · rw [← real_inner_self_eq_norm_sq]
    simpa [pow_two] using W.integral_noise_product f f

private theorem whiteNoise_zero (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) :
    W.evaluate 0 =ᵐ[P] fun _ ↦ 0 := by
  have h := (W.linearIsometry_coeFn 0).symm
  rw [map_zero] at h
  filter_upwards [h, Lp.coeFn_zero ℝ 2 P] with ω hω h0
  rw [hω, h0, Pi.zero_apply]

def unitTorusWhiteNoise (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (ω : Ω) : UnitTorusDistribution :=
  FourierDistribution.ofCoefficient (fun i ↦ W.evaluate (realTorusMode i) ω)

theorem measurable_unitTorusWhiteNoise
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) : Measurable (unitTorusWhiteNoise W) :=
  FourierDistribution.measurable_ofCoefficient.comp (measurable_pi_lambda _ fun i ↦
    W.measurable_evaluate (realTorusMode i))

theorem ae_coeff_unitTorusWhiteNoise (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) :
    ∀ᵐ ω ∂P, ∀ i, (unitTorusWhiteNoise W ω).coeff i = W.evaluate (realTorusMode i) ω := by
  have h := FourierDistribution.ae_coeff_of_secondMoment
    (weight := unitTorusModeWeight) (fun i ↦ W.measurable_evaluate (realTorusMode i))
    (fun i ↦ zero_lt_one.trans_le (one_le_unitTorusModeWeight i))
    unitTorusModeWeight_inverse_sum zero_le_one
    (fun i ↦ ⟨(whiteNoise_square W _).1, (whiteNoise_square W _).2.trans_le (by
      simpa using pow_le_pow_left₀ (norm_nonneg _) (realTorusMode_norm_le i) 2)⟩)
  exact h.mono fun _ hω i ↦ congrFun hω i

/-- The literal matrix coefficients of the limiting kernel (GM_{mathcal W}G),
including the prescribed beta normalization. -/
def unitTorusGaussianPair (W W' : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (b m : ℝ) (hm : 0 < m) (p : RealTorusMode × RealTorusMode) : Ω → ℝ :=
  gaussianProbe W W' b 0 (greenModeProduct m hm p.1 p.2)

theorem measurable_unitTorusGaussianPair (W W' : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (b m : ℝ) (hm : 0 < m) (p : RealTorusMode × RealTorusMode) :
    Measurable (unitTorusGaussianPair W W' b m hm p) :=
  (W.measurable_evaluate _).add (W'.measurable_evaluate _)

private theorem unitTorusGaussianPair_square (W W' : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (b m : ℝ) (hm : 0 < m) (p : RealTorusMode × RealTorusMode) :
    Integrable (fun ω ↦ unitTorusGaussianPair W W' b m hm p ω ^ 2) P ∧
      (∫ ω, unitTorusGaussianPair W W' b m hm p ω ^ 2 ∂P) ≤
        2 * (|b⁻¹| * m⁻¹ ^ 2) ^ 2 + 2 * (|independentCoefficient b| * m⁻¹ ^ 2) ^ 2 := by
  let g := greenModeProduct m hm p.1 p.2
  let u := b⁻¹ • g
  let v := independentCoefficient b • g
  have hu := whiteNoise_square W u
  have hv := whiteNoise_square W' v
  have hEq : unitTorusGaussianPair W W' b m hm p =
      fun ω ↦ W.evaluate u ω + W'.evaluate v ω := by
    funext ω
    simp [unitTorusGaussianPair, gaussianProbe, u, v, g]
  rw [hEq]
  have hdom := (hu.1.const_mul 2).add (hv.1.const_mul 2)
  have hle (ω : Ω) :
      (W.evaluate u ω + W'.evaluate v ω) ^ 2 ≤
        2 * W.evaluate u ω ^ 2 + 2 * W'.evaluate v ω ^ 2 := by
    nlinarith [sq_nonneg (W.evaluate u ω - W'.evaluate v ω)]
  have ht : Integrable (fun ω ↦ (W.evaluate u ω + W'.evaluate v ω) ^ 2) P := by
    refine hdom.mono'
      (((W.measurable_evaluate u).add (W'.measurable_evaluate v)).pow_const 2).aestronglyMeasurable ?_
    exact .of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hle ω
  refine ⟨ht, ?_⟩
  calc
    _ ≤ ∫ ω, 2 * W.evaluate u ω ^ 2 + 2 * W'.evaluate v ω ^ 2 ∂P :=
      integral_mono_ae ht hdom (.of_forall hle)
    _ = 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
      rw [integral_add (hu.1.const_mul _) (hv.1.const_mul _), integral_const_mul,
        integral_const_mul, hu.2, hv.2]
    _ ≤ _ := by
      simp only [u, v, norm_smul, Real.norm_eq_abs]
      have h := greenModeProduct_norm_le m hm p.1 p.2
      gcongr

def unitTorusGaussianKernel (W W' : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (b m : ℝ) (hm : 0 < m) (ω : Ω) : UnitTorusSymmetricKernel := by
  let c (p : RealTorusMode × RealTorusMode) := unitTorusGaussianPair W W' b m hm p ω
  have hc (i j : RealTorusMode) : c (i, j) = c (j, i) := by
    dsimp [c, unitTorusGaussianPair]
    rw [greenModeProduct_symm]
  refine ⟨FourierDistribution.ofCoefficient c, fun i j ↦ ?_⟩
  by_cases hg : ∃ bound, c ∈ distributionCoefficientBox unitTorusKernelWeight bound
  · rw [FourierDistribution.coeff_ofCoefficient_of_growth hg, hc]
  · unfold FourierDistribution.ofCoefficient
    simp [hg]

theorem measurable_unitTorusGaussianKernel (W W' : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (b m : ℝ) (hm : 0 < m) : Measurable (unitTorusGaussianKernel W W' b m hm) := by
  apply Measurable.subtype_mk
  exact FourierDistribution.measurable_ofCoefficient.comp (measurable_pi_lambda _
    (measurable_unitTorusGaussianPair W W' b m hm))

theorem ae_coeff_unitTorusGaussianKernel (W W' : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (b m : ℝ) (hm : 0 < m) :
    ∀ᵐ ω ∂P, ∀ p, (unitTorusGaussianKernel W W' b m hm ω).1.coeff p =
      unitTorusGaussianPair W W' b m hm p ω := by
  have h := FourierDistribution.ae_coeff_of_secondMoment (weight := unitTorusKernelWeight)
    (measurable_unitTorusGaussianPair W W' b m hm)
    (fun i ↦ zero_lt_one.trans_le (one_le_unitTorusKernelWeight i))
    unitTorusKernelWeight_inverse_sum (by positivity)
    (unitTorusGaussianPair_square W W' b m hm)
  exact h.mono fun _ hω p ↦ congrFun hω p

def unitTorusLimitDistribution (W W' : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (b m : ℝ) (hm : 0 < m) (ω : Ω) : UnitTorusJointDistribution :=
  (unitTorusWhiteNoise W ω, unitTorusGaussianKernel W W' b m hm ω)

theorem measurable_unitTorusLimitDistribution (W W' : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (b m : ℝ) (hm : 0 < m) : Measurable (unitTorusLimitDistribution W W' b m hm) :=
  (measurable_unitTorusWhiteNoise W).prodMk (measurable_unitTorusGaussianKernel W W' b m hm)

theorem ae_unitTorusLimitDistribution_coordinate (W W' : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (strength m : ℝ) (hm : 0 < m) (j : ℕ) :
    (fun ω ↦ unitTorusJointCoordinates (unitTorusLimitDistribution W W' (beta strength) m hm ω) j)
      =ᵐ[P] gaussianProbe W W' (beta strength)
        (unitTorusPhysicalProbe m hm j).noiseTest (unitTorusPhysicalProbe m hm j).greenTest := by
  unfold unitTorusJointCoordinates unitTorusPhysicalProbe
  cases hJ : unitTorusProbeEnumeration j with
  | inl i =>
    filter_upwards [ae_coeff_unitTorusWhiteNoise W, whiteNoise_zero W'] with ω ho h0
    rw [noiseModeProbe_greenTest]
    simpa only [unitTorusLimitDistribution, jointDistributionProbeValue, noiseModeProbe,
      gaussianProbe, smul_zero, add_zero, h0] using ho i
  | inr p =>
    obtain ⟨i, k⟩ := p
    let b := beta strength
    let a : Fin 3 → ℝ := ![1, 2, 1]
    let q : Fin 3 → RealTorusL2 := ![greenModeProduct m hm i i, greenModeProduct m hm i k,
      greenModeProduct m hm k k]
    have hAdd := gaussianProbe_sum W W' b a (fun _ ↦ 0) q
    filter_upwards [ae_coeff_unitTorusGaussianKernel W W' b m hm, hAdd] with ω hK hω
    change jointDistributionProbeValue (unitTorusLimitDistribution W W' b m hm ω) (Sum.inr (i, k)) =
      gaussianProbe W W' b 0 (sumModeProbe m hm i k).greenTest ω
    change ((∑ t, a t * gaussianProbe W W' b 0 (q t) ω) =
      gaussianProbe W W' b (∑ t, a t • 0) (∑ t, a t • q t) ω) at hω
    simp only [unitTorusLimitDistribution, jointDistributionProbeValue, hK, unitTorusGaussianPair]
    simpa [a, q, Fin.sum_univ_three, sumModeProbe_greenTest] using hω

def unitTorusObservedDistribution (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (m strength ε : ℝ) (hm : 0 < m) (R : Ω → UnitTorusOperator) (ω : Ω) :
    UnitTorusJointDistribution :=
  (unitTorusWhiteNoise W ω, unitTorusOperatorDistribution (normalizedKernel m strength ε hm (R ω)))

theorem measurable_unitTorusObservedDistribution (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (m strength ε : ℝ) (hm : 0 < m) {R : Ω → UnitTorusOperator} (hR : Measurable R) :
    Measurable (unitTorusObservedDistribution W m strength ε hm R) :=
  (measurable_unitTorusWhiteNoise W).prodMk
    (measurable_unitTorusOperatorDistribution.comp
      ((continuous_normalizedKernel m strength ε hm).measurable.comp hR))

theorem ae_unitTorusObservedDistribution_coordinate (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (m strength ε : ℝ) (hm : 0 < m) (R : Ω → UnitTorusOperator) (j : ℕ) :
    (fun ω ↦ unitTorusJointCoordinates (unitTorusObservedDistribution W m strength ε hm R ω) j)
      =ᵐ[P] (fun ω ↦ W.evaluate (unitTorusPhysicalProbe m hm j).noiseTest ω +
        normalizedMatrix m strength ε hm (R ω) (unitTorusPhysicalProbe m hm j).test
          (unitTorusPhysicalProbe m hm j).test) := by
  unfold unitTorusJointCoordinates unitTorusPhysicalProbe
  cases hJ : unitTorusProbeEnumeration j with
  | inl i =>
    filter_upwards [ae_coeff_unitTorusWhiteNoise W] with ω hω
    simpa [unitTorusObservedDistribution, jointDistributionProbeValue, noiseModeProbe, normalizedMatrix]
      using hω i
  | inr p =>
    obtain ⟨i, k⟩ := p
    filter_upwards [whiteNoise_zero W] with ω hω
    simp [unitTorusObservedDistribution, jointDistributionProbeValue, sumModeProbe, hω,
      unitTorusOperatorPair_polarized, normalizedMatrix]

/-- The deterministic smooth mollifier used in the fixed-mass model. -/
structure UnitTorusMollifier where
  φ : Coordinates 4 → ℝ
  radius : ℝ
  bound : ℝ
  radius_nonneg : 0 ≤ radius
  support : ∀ z, radius < ‖z‖ → φ z = 0
  bounded : ∀ z, |φ z| ≤ bound
  smooth : ContDiff ℝ (⊤ : ℕ∞) φ
  even : ∀ z, φ (-z) = φ z
  nonneg : ∀ z, 0 ≤ φ z
  mass : (∫ z, φ z) = 1

private theorem UnitTorusMollifier.exists_sample (m : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) {ε : ℝ} (hε : 0 < ε) :
    ∃ ξ : Ω → C(UnitTorus, ℂ), StronglyMeasurable ξ ∧
      (∀ ω x, (ξ ω x).im = 0) ∧ ∀ x, (fun ω => ξ ω x) =ᵐ[P] (fun ω =>
        (W.evaluate (microscopicNoiseTest hε m.radius_nonneg m.smooth.continuous.measurable
          m.support m.bounded x) ω : ℂ)) :=
  exists_microscopicNoise W hε m.radius_nonneg (m.smooth.of_le (by simp)) m.support m.bounded

def UnitTorusMollifier.sample (m : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) (ε : ℝ) : Ω → C(UnitTorus, ℂ) :=
  if hε : 0 < ε then Classical.choose (m.exists_sample W hε) else fun _ ↦ 0

theorem UnitTorusMollifier.measurable_sample (m : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) (ε : ℝ) :
    Measurable (m.sample W ε) := by
  by_cases hε : 0 < ε
  · rw [sample, dif_pos hε]
    exact (Classical.choose_spec (m.exists_sample W hε)).1.measurable
  · rw [sample, dif_neg hε]
    exact measurable_const

theorem UnitTorusMollifier.stronglyMeasurable_sample (m : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) (ε : ℝ) :
    StronglyMeasurable (m.sample W ε) := by
  by_cases hε : 0 < ε
  · rw [sample, dif_pos hε]
    exact (Classical.choose_spec (m.exists_sample W hε)).1
  · rw [sample, dif_neg hε]
    exact stronglyMeasurable_const

theorem UnitTorusMollifier.sample_real (m : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) (ε : ℝ) (ω : Ω) (x : UnitTorus) :
    (m.sample W ε ω x).im = 0 := by
  by_cases hε : 0 < ε
  · rw [sample, dif_pos hε]
    exact (Classical.choose_spec (m.exists_sample W hε)).2.1 ω x
  · rw [sample, dif_neg hε, ContinuousMap.zero_apply, Complex.zero_im]

theorem UnitTorusMollifier.sample_ae (m : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) {ε : ℝ} (hε : 0 < ε) (x : UnitTorus) :
    (fun ω ↦ m.sample W ε ω x) =ᵐ[P]
      (fun ω ↦ (W.evaluate (microscopicNoiseTest hε m.radius_nonneg m.smooth.continuous.measurable
        m.support m.bounded x) ω : ℂ)) := by
  rw [sample, dif_pos hε]
  exact (Classical.choose_spec (m.exists_sample W hε)).2.2 x

/-- Assemble the physical law data from bounded inverse versions and the
given white noises. The fields realizing the laws, the probe family, and
the distribution-valued versions are obtained from the torus operators. -/
def unitTorusPhysicalLawData (p : ProbabilityMeasure Ω) (m : ℝ) (hm : 0 < m)
    (strength : ℝ) (φ : UnitTorusMollifier)
    (W W' : WhiteNoiseLaw (volume : Measure UnitTorus) (p : Measure Ω))
    (hind : ∀ f g, IndepFun (W.evaluate f) (W'.evaluate g) (p : Measure Ω))
    (R : (ℝ → ℝ) → ℝ → Ω → UnitTorusOperator)
    (hR : ∀ C ε, Measurable (R C ε)) :
    PhysicalLawData p m hm strength UnitTorusJointDistribution where
  coordinate := unitTorusJointCoordinates
  continuous_coordinate := continuous_unitTorusJointCoordinates
  injective_coordinate := injective_unitTorusJointCoordinates
  probe := unitTorusPhysicalProbe m hm
  white := W
  independentWhite := W'
  independent := hind
  mollifiedNoise := φ.sample W
  realInverse := R
  observed := fun C ε ↦ unitTorusObservedDistribution W m strength ε hm (R C ε)
  limit := unitTorusLimitDistribution W W' (beta strength) m hm
  measurable_observed C ε := measurable_unitTorusObservedDistribution W m strength ε hm (hR C ε)
  measurable_limit := measurable_unitTorusLimitDistribution W W' (beta strength) m hm
  microscopic_mollifier := φ.φ
  radius := φ.radius
  mollifier_bound := φ.bound
  radius_nonneg := φ.radius_nonneg
  measurable_mollifier := φ.smooth.continuous.measurable
  mollifier_support := φ.support
  mollifier_bounded := φ.bounded
  mollifier_smooth := φ.smooth
  mollifier_even := φ.even
  mollifier_nonneg := φ.nonneg
  mollifier_mass := φ.mass
  observes_mollification hε x := φ.sample_ae W hε x
  observes_original C ε j := ae_unitTorusObservedDistribution_coordinate W m strength ε hm (R C ε) j
  observes_limit j := ae_unitTorusLimitDistribution_coordinate W W' strength m hm j

/-- The physical version uses the Borel inverse of the closed operator
constructed from the free domain. -/
def unitTorusCanonicalLawData (p : ProbabilityMeasure Ω) (m : ℝ) (hm : 0 < m)
    (strength : ℝ) (φ : UnitTorusMollifier)
    (W W' : WhiteNoiseLaw (volume : Measure UnitTorus) (p : Measure Ω))
    (hind : ∀ f g, IndepFun (W.evaluate f) (W'.evaluate g) (p : Measure Ω)) :
    PhysicalLawData p m hm strength UnitTorusJointDistribution :=
  unitTorusPhysicalLawData p m hm strength φ W W' hind
    (fun C ε ω ↦ fixedMassInverseVersion m hm strength ε (C ε) (φ.sample W ε ω))
    (fun C ε ↦ (measurable_fixedMassInverseVersion m hm strength ε (C ε)).comp
        (φ.measurable_sample W ε))

end FixedMass
