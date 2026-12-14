import FixedMass.Model
import FixedMass.Shooting
import FixedMass.Law
import FixedMass.Cone
import FixedMass.CompactLaw
import FixedMass.GaussianTail
import FixedMass.Terminal
import FixedMass.Spectrum

/-! The fixed-mass limit from the analytic inputs in §§2–11. The
distribution spaces enter through their continuous separating coordinates. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace Topology

noncomputable section
namespace FixedMass

variable {Ω ι E : Type*} [MeasurableSpace Ω] [TopologicalSpace E]
  [MeasurableSpace E] [BorelSpace E] [T2Space E]

/-- The mean flow including the intervals inserted at screening jumps. -/
structure TuningData where
  mean : ℝ → ℝ → ℝ
  endTime : ℝ
  band : ℝ
  lower : ℝ
  upper : ℝ
  band_pos : 0 < band
  end_nonneg : 0 ≤ endTime
  lower_le_upper : lower ≤ upper
  continuous_mean : Continuous (Function.uncurry mean)
  left_initial : band < mean lower 0
  right_initial : mean upper 0 < -band
  barrier : ∀ c ∈ Icc lower upper, PathBarrier (mean c) endTime band

def TuningData.Tuned (d : TuningData) (c : ℝ) : Prop :=
  c ∈ Icc d.lower d.upper ∧ d.mean c d.endTime = 0 ∧
    ∀ t ∈ Icc 0 d.endTime, |d.mean c t| < d.band

theorem TuningData.exists_tuned (d : TuningData) : ∃ c, d.Tuned c :=
  exists_tuned_parameter d.band_pos d.end_nonneg d.lower_le_upper d.continuous_mean
    d.left_initial d.right_initial d.barrier

/-- Four comparisons in order, starting at the original real inverse.
The effective observation includes the same linear noise phase as the
original observation. -/
structure PhaseInput (P : Measure Ω) (l : Filter ι) (original : ι → ℂ) (variance : ℝ) where
  originalComplex : ι → ℂ
  modifiedComplex : ι → ℂ
  modifiedReal : ι → Ω → ℝ
  effective : ι → Ω → ℝ
  originalBoundaryError : ι → ℝ
  screeningError : ι → ℝ
  modifiedBoundaryError : ι → ℝ
  terminalError : ι → ℝ
  terminalGood : ι → Set Ω
  original_boundary : ∀ᶠ i in l, ‖original i - originalComplex i‖ ≤ originalBoundaryError i
  screening : ∀ᶠ i in l, ‖originalComplex i - modifiedComplex i‖ ≤ screeningError i
  modified_boundary : ∀ᶠ i in l,
    ‖modifiedComplex i - testedCharacteristic P (modifiedReal i) 1‖ ≤ modifiedBoundaryError i
  measurable_modifiedReal : ∀ i, Measurable (modifiedReal i)
  measurable_terminalGood : ∀ i, MeasurableSet (terminalGood i)
  terminal : ∀ᶠ i in l, 0 ≤ terminalError i ∧ ∀ ω ∈ terminalGood i,
    |modifiedReal i ω - effective i ω| ≤ terminalError i
  original_rate : Tendsto originalBoundaryError l (𝓝 0)
  screening_rate : Tendsto screeningError l (𝓝 0)
  modified_rate : Tendsto modifiedBoundaryError l (𝓝 0)
  terminal_rate : Tendsto terminalError l (𝓝 0)
  terminal_bad_rate : Tendsto (fun i ↦ (P (terminalGood i)ᶜ).toReal) l (𝓝 0)
  measurable_effective : ∀ i, Measurable (effective i)
  integrable_effective : ∀ i k, Integrable (fun ω ↦ effective i ω ^ k) P
  first : Tendsto (fun i ↦ realTestedCumulant P (effective i) 1) l (𝓝 0)
  second : Tendsto (fun i ↦ realTestedCumulant P (effective i) 2) l (𝓝 variance)
  higher : ∀ k ≥ 3, Tendsto (fun i ↦ realTestedCumulant P (effective i) k) l (𝓝 0)

theorem PhaseInput.tendsto {P : Measure Ω} [IsProbabilityMeasure P] {l : Filter ι}
    [l.IsCountablyGenerated] {original : ι → ℂ} {v : ℝ} (h : PhaseInput P l original v) :
    Tendsto original l (𝓝 (centeredGaussianChar v 1)) := by
  have hTerminal : ∀ᶠ i in l,
      ‖testedCharacteristic P (h.modifiedReal i) 1 - testedCharacteristic P (h.effective i) 1‖ ≤
        h.terminalError i + 2 * (P (h.terminalGood i)ᶜ).toReal := by
    filter_upwards [h.terminal] with i hi
    exact norm_testedCharacteristic_sub_le_of_good_event (h.measurable_modifiedReal i)
      (h.measurable_effective i) (h.measurable_terminalGood i) hi.1 hi.2
  have hTerminalRate : Tendsto (fun i ↦ h.terminalError i + 2 * (P (h.terminalGood i)ᶜ).toReal)
      l (𝓝 0) := by
    have hc : Tendsto (fun _ : ι ↦ (2 : ℝ)) l (𝓝 2) := tendsto_const_nhds
    simpa only [mul_zero, add_zero] using h.terminal_rate.add (hc.mul h.terminal_bad_rate)
  exact real_axis_characteristic h.original_boundary h.screening h.modified_boundary hTerminal
    h.original_rate h.screening_rate h.modified_rate hTerminalRate
    (tendsto_testedCharacteristic_of_actual_cumulants h.measurable_effective h.integrable_effective
      h.first h.second h.higher 1)

/-- Finite projections of the joint noise/kernel coordinates. -/
def vectorCoordinates (π : E → ℕ → ℝ) (n : ℕ) (x : E) : EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm (finiteCoordinates n (π x))

omit [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] [T2Space E] in
@[simp] theorem vectorCoordinates_apply (π : E → ℕ → ℝ) (n : ℕ) (x : E) (j : Fin n) :
    vectorCoordinates π n x j = π x j := rfl

omit [MeasurableSpace E] [BorelSpace E] [T2Space E] in
theorem continuous_vectorCoordinates {π : E → ℕ → ℝ} (hπ : Continuous π) (n : ℕ) :
    Continuous (vectorCoordinates π n) :=
  (PiLp.continuous_equiv_symm _ _).comp ((continuous_finiteCoordinates n).comp hπ)

def vectorLaw (p : ProbabilityMeasure E) {π : E → ℕ → ℝ} (hπ : Continuous π) (n : ℕ) :
    ProbabilityMeasure (EuclideanSpace ℝ (Fin n)) :=
  p.map (continuous_vectorCoordinates hπ n).measurable.aemeasurable

private theorem map_comp_law {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (p : ProbabilityMeasure A) {f : A → B} {g : B → C}
    (hf : Measurable f) (hg : Measurable g) :
    (p.map hf.aemeasurable).map hg.aemeasurable = p.map (hg.comp hf).aemeasurable := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  exact Measure.map_map hg hf

omit [T2Space E] in
theorem charFun_vectorLaw {P : ProbabilityMeasure Ω} {U : Ω → E} (hU : Measurable U)
    {π : E → ℕ → ℝ} (hπ : Continuous π) (n : ℕ) (t : EuclideanSpace ℝ (Fin n)) :
    charFun (vectorLaw (P.map hU.aemeasurable) hπ n : Measure _) t =
      testedCharacteristic (P : Measure Ω) (fun ω ↦ ∑ j : Fin n, t j * π (U ω) j) 1 := by
  rw [vectorLaw, map_comp_law P hU (continuous_vectorCoordinates hπ n).measurable,
    ProbabilityMeasure.toMeasure_map, charFun_apply]
  have hphase : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦
      Complex.exp ((⟪x, t⟫_ℝ : ℂ) * Complex.I)) :=
    Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
        continuous_const)
  rw [integral_map ((continuous_vectorCoordinates hπ n).measurable.comp hU).aemeasurable
    hphase.aestronglyMeasurable]
  simp [testedCharacteristic, PiLp.inner_apply, RCLike.inner_apply', mul_comm _ (t _)]

/-- Finite-dimensional subsequence compactness as used in §10.4. -/
def FiniteLawCompactness (l : Filter ι) {π : E → ℕ → ℝ} (hπ : Continuous π)
    (μ : ι → ProbabilityMeasure E) : Prop :=
  ∀ (n : ℕ) (s : ℕ → ι), Tendsto s atTop l →
    ∃ (k : ℕ → ℕ) (η : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))),
      StrictMono k ∧ Tendsto (fun j ↦ vectorLaw (μ (s (k j))) hπ n) atTop (𝓝 η)

def CommonCompactContainment (l : Filter ι) (μ : ι → ProbabilityMeasure E)
    (ν : ProbabilityMeasure E) : Prop :=
  ∀ δ > (0 : ℝ≥0∞), ∃ K : Set E, IsCompact K ∧ (ν : Measure E) Kᶜ ≤ δ ∧
    ∀ᶠ i in l, (μ i : Measure E) Kᶜ ≤ δ

theorem joint_law_of_positive_probes {l : Filter ι} [l.IsCountablyGenerated]
    {π : E → ℕ → ℝ} (hπ : Continuous π) (hInj : Injective π)
    {μ : ι → ProbabilityMeasure E} {ν : ProbabilityMeasure E}
    (hCompact : CommonCompactContainment l μ ν) (hFinite : FiniteLawCompactness l hπ μ)
    (hExp : ∀ (n : ℕ) (j : Fin n) (a : ℝ), 0 < a →
      Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.exp (a * |x j|))
        (vectorLaw ν hπ n : Measure _))
    (hChar : ∀ (n : ℕ) (t : EuclideanSpace ℝ (Fin n)), (∀ j, 0 ≤ t j) →
      Tendsto (fun i ↦ charFun (vectorLaw (μ i) hπ n : Measure _) t) l
        (𝓝 (charFun (vectorLaw ν hπ n : Measure _) t))) :
    Tendsto μ l (𝓝 ν) := by
  apply probabilityMeasure_tendsto_of_compact_pushforward hπ hInj hCompact
  apply probabilityMeasure_tendsto_of_finite_coordinates
  intro n
  have hVec := probabilityMeasure_tendsto_of_nonneg_coordinates_of_target_exp_moments
    (hFinite n) (hExp n) (hChar n)
  have hForget : Continuous (EuclideanSpace.equiv (Fin n) ℝ) := PiLp.continuous_equiv _ _
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
    (fun i ↦ vectorLaw (μ i) hπ n) (vectorLaw ν hπ n) hVec hForget
  have hEq (p : ProbabilityMeasure E) :
      (vectorLaw p hπ n).map hForget.measurable.aemeasurable =
        (p.map hπ.measurable.aemeasurable).map
          (continuous_finiteCoordinates n).measurable.aemeasurable := by
    rw [vectorLaw, map_comp_law p (continuous_vectorCoordinates hπ n).measurable hForget.measurable,
      map_comp_law p hπ.measurable (continuous_finiteCoordinates n).measurable]
  simpa only [hEq] using h

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- Diagonal Green tests indexed together with the noise tests. For a
kernel coordinate we take the noise test to be zero. Polarization of
sums of smooth Fourier modes gives separating coordinates. -/
structure PhysicalProbe (m : ℝ) (hm : 0 < m) where
  noiseTest : RealTorusL2
  test : UnitTorusL2
  real_test : ∀ᵐ x ∂(volume : Measure UnitTorus), (test x).im = 0
  real_green : ∀ᵐ x ∂(volume : Measure UnitTorus), (bareGreen m hm test x).im = 0
  green_memLp : MemLp (fun x ↦ (bareGreen m hm test x).re * (bareGreen m hm test x).re)
    2 (volume : Measure UnitTorus)

def PhysicalProbe.greenTest {m : ℝ} {hm : 0 < m} (q : PhysicalProbe m hm) : RealTorusL2 :=
  greenProductTest m hm q.test q.test q.green_memLp

/-- Observable versions of the microscopic and limiting random
distributions. The coordinates of the original kernel are tied to the
physical normalized inverse on the unit torus. -/
structure PhysicalLawData (P : ProbabilityMeasure Ω) (m : ℝ) (hm : 0 < m)
    (strength : ℝ) (E : Type*) [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] where
  coordinate : E → ℕ → ℝ
  continuous_coordinate : Continuous coordinate
  injective_coordinate : Injective coordinate
  probe : ℕ → PhysicalProbe m hm
  white : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)
  independentWhite : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)
  independent : ∀ f g, IndepFun (white.evaluate f) (independentWhite.evaluate g) (P : Measure Ω)
  mollifiedNoise : ℝ → Ω → C(UnitTorus, ℂ)
  realInverse : (ℝ → ℝ) → ℝ → Ω → UnitTorusOperator
  observed : (ℝ → ℝ) → ℝ → Ω → E
  limit : Ω → E
  measurable_observed : ∀ C ε, Measurable (observed C ε)
  measurable_limit : Measurable limit
  microscopic_mollifier : Coordinates 4 → ℝ
  radius : ℝ
  mollifier_bound : ℝ
  radius_nonneg : 0 ≤ radius
  measurable_mollifier : Measurable microscopic_mollifier
  mollifier_support : ∀ z, radius < ‖z‖ → microscopic_mollifier z = 0
  mollifier_bounded : ∀ z, |microscopic_mollifier z| ≤ mollifier_bound
  mollifier_smooth : ContDiff ℝ (⊤ : ℕ∞) microscopic_mollifier
  mollifier_even : ∀ z, microscopic_mollifier (-z) = microscopic_mollifier z
  mollifier_nonneg : ∀ z, 0 ≤ microscopic_mollifier z
  mollifier_mass : (∫ z, microscopic_mollifier z) = 1
  observes_mollification : ∀ {ε : ℝ} (hε : 0 < ε) (x : UnitTorus),
    (fun ω ↦ mollifiedNoise ε ω x) =ᵐ[(P : Measure Ω)]
      (fun ω ↦ (white.evaluate (microscopicNoiseTest hε radius_nonneg measurable_mollifier
        mollifier_support mollifier_bounded x) ω : ℂ))
  observes_original : ∀ C ε j, (fun ω ↦ coordinate (observed C ε ω) j) =ᵐ[(P : Measure Ω)]
    (fun ω ↦ white.evaluate (probe j).noiseTest ω +
      normalizedMatrix m strength ε hm (realInverse C ε ω) (probe j).test (probe j).test)
  observes_limit : ∀ j, (fun ω ↦ coordinate (limit ω) j) =ᵐ[(P : Measure Ω)]
    gaussianProbe white independentWhite (beta strength) (probe j).noiseTest (probe j).greenTest

abbrev cutoffFilter : Filter ℝ := 𝓝[>] (0 : ℝ)

section Physical

variable {P : ProbabilityMeasure Ω} {m strength : ℝ} {hm : 0 < m}
  (model : PhysicalLawData P m hm strength E)

def PhysicalLawData.originalLaw (C : ℝ → ℝ) (ε : ℝ) : ProbabilityMeasure E :=
  P.map (model.measurable_observed C ε).aemeasurable

def PhysicalLawData.limitLaw : ProbabilityMeasure E :=
  P.map model.measurable_limit.aemeasurable

def PhysicalLawData.noiseDirection {n : ℕ} (t : EuclideanSpace ℝ (Fin n)) : RealTorusL2 :=
  ∑ j : Fin n, t j • (model.probe j).noiseTest

def PhysicalLawData.kernelDirection {n : ℕ} (t : EuclideanSpace ℝ (Fin n)) : RealTorusL2 :=
  ∑ j : Fin n, t j • (model.probe j).greenTest

omit [T2Space E] in
theorem PhysicalLawData.original_phase (C : ℝ → ℝ) (ε : ℝ)
    {n : ℕ} (t : EuclideanSpace ℝ (Fin n)) :
    charFun (vectorLaw (model.originalLaw C ε) model.continuous_coordinate n : Measure _) t =
      testedCharacteristic (P : Measure Ω)
        (fun ω ↦ ∑ j : Fin n, t j * (model.white.evaluate (model.probe j).noiseTest ω +
          normalizedMatrix m strength ε hm (model.realInverse C ε ω)
            (model.probe j).test (model.probe j).test)) 1 := by
  rw [PhysicalLawData.originalLaw, charFun_vectorLaw (model.measurable_observed C ε)
    model.continuous_coordinate]
  unfold testedCharacteristic
  apply integral_congr_ae
  filter_upwards [ae_all_iff.2 (fun j : Fin n ↦ model.observes_original C ε j)] with ω hω
  apply congrArg (fun x : ℝ ↦ Complex.exp (((1 * x : ℝ) : ℂ) * Complex.I))
  exact Finset.sum_congr rfl fun j _ ↦ congrArg (t j * ·) (hω j)

omit [T2Space E] in
theorem PhysicalLawData.limit_coordinate_mixture (hstrength : 0 < strength)
    (hcrit : strength < lambdaCritical) (j : ℕ) :
    (fun ω ↦ model.coordinate (model.limit ω) j) =ᵐ[(P : Measure Ω)]
      (fun ω ↦ model.white.evaluate (model.probe j).noiseTest ω + (beta strength)⁻¹ ^ 2 *
        (beta strength * model.white.evaluate (model.probe j).greenTest ω +
          Real.sqrt (1 - beta strength ^ 2) *
            model.independentWhite.evaluate (model.probe j).greenTest ω)) :=
  (model.observes_limit j).trans (gaussianProbe_eq_mixture model.white model.independentWhite
    (ne_of_gt (beta_properties hstrength hcrit).1) (model.probe j).noiseTest (model.probe j).greenTest)

omit [T2Space E] in
theorem PhysicalLawData.limit_phase {n : ℕ} (t : EuclideanSpace ℝ (Fin n))
    (hstrength : 0 < strength) (hcrit : strength < lambdaCritical) :
    charFun (vectorLaw model.limitLaw model.continuous_coordinate n : Measure _) t =
      centeredGaussianChar
        (jointVariance (beta strength) (model.noiseDirection t) (model.kernelDirection t)) 1 := by
  have hb := beta_properties hstrength hcrit
  rw [PhysicalLawData.limitLaw, charFun_vectorLaw model.measurable_limit
    model.continuous_coordinate]
  have ha :
      (fun ω ↦ ∑ j : Fin n, t j * model.coordinate (model.limit ω) j) =ᵐ[(P : Measure Ω)]
        gaussianProbe model.white model.independentWhite (beta strength)
          (model.noiseDirection t) (model.kernelDirection t) := by
    refine Filter.EventuallyEq.trans ?_ (gaussianProbe_sum model.white model.independentWhite
      (beta strength) (fun j : Fin n ↦ t j) (fun j ↦ (model.probe j).noiseTest)
      (fun j ↦ (model.probe j).greenTest))
    filter_upwards [ae_all_iff.2 (fun j : Fin n ↦ model.observes_limit j)] with ω hω
    exact Finset.sum_congr rfl fun j _ ↦ congrArg (t j * ·) (hω j)
  have hchar := gaussianProbe_characteristic model.white model.independentWhite
    model.independent hb.1 hb.2.1 (model.noiseDirection t) (model.kernelDirection t)
  rw [← hchar]
  unfold testedCharacteristic
  exact integral_congr_ae (ha.mono fun _ hω ↦
    congrArg (fun x : ℝ ↦ Complex.exp (((1 * x : ℝ) : ℂ) * Complex.I)) hω)

omit [T2Space E] in
theorem PhysicalLawData.limit_exp_moments (hstrength : 0 < strength)
    (hcrit : strength < lambdaCritical) (n : ℕ) (j : Fin n) (a : ℝ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.exp (a * |x j|))
      (vectorLaw model.limitLaw model.continuous_coordinate n : Measure _) := by
  have hb := beta_properties hstrength hcrit
  let probe := model.probe j
  let v := jointVariance (beta strength) probe.noiseTest probe.greenTest
  have hv : 0 ≤ v := by
    dsimp [v]
    rw [jointVariance_eq_norms hb.1 hb.2.1]
    positivity
  apply integrable_exp_abs_coordinate_of_centeredGaussianChar j hv
  intro t
  rw [model.limit_phase (EuclideanSpace.single j t) hstrength hcrit]
  have hN : model.noiseDirection (EuclideanSpace.single j t) = t • probe.noiseTest := by
    classical
    change (∑ i : Fin n, EuclideanSpace.single j t i • (model.probe i).noiseTest) =
      t • (model.probe j).noiseTest
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [EuclideanSpace.single_apply, hi]
    · simp
  have hK : model.kernelDirection (EuclideanSpace.single j t) = t • probe.greenTest := by
    classical
    change (∑ i : Fin n, EuclideanSpace.single j t i • (model.probe i).greenTest) =
      t • (model.probe j).greenTest
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [EuclideanSpace.single_apply, hi]
    · simp
  rw [hN, hK, jointVariance_smul]
  simp only [centeredGaussianChar, one_pow, mul_one, v, mul_comm t]
  congr 2
  ring

/-- Analytic inputs used after the counterterm has reached the terminal
centering condition. The real inverse is only required almost surely. -/
structure FixedMassInputs (C : ℝ → ℝ) where
  inverse : ∀ ε ∈ Ioo (0 : ℝ) 1, ∀ᵐ ω ∂(P : Measure Ω),
    IsDomainInverse (fixedMassOperator m strength ε (C ε) (model.mollifiedNoise ε ω))
      (model.realInverse C ε ω)
  compact : CommonCompactContainment cutoffFilter (model.originalLaw C) model.limitLaw
  finite : FiniteLawCompactness cutoffFilter model.continuous_coordinate (model.originalLaw C)
  phases : ∀ (n : ℕ) (t : EuclideanSpace ℝ (Fin n)), (∀ j, 0 ≤ t j) →
    PhaseInput (P : Measure Ω) cutoffFilter
      (fun ε ↦ charFun (vectorLaw (model.originalLaw C ε) model.continuous_coordinate n : Measure _) t)
      (jointVariance (beta strength) (model.noiseDirection t) (model.kernelDirection t))

/-- Theorem 1.1 at an arbitrary fixed positive mass and every subcritical
coupling. The deterministic counterterm is chosen by shooting; the same
counterterm enters the real inverse and the limiting joint law. -/
theorem fixed_mass_joint_limit
    (hstrength : 0 < strength) (hcrit : strength < lambdaCritical)
    (tuning : ℝ → ℝ → ℝ → TuningData)
    (inputs : ∀ ν ∈ Ioo (0 : ℝ) 1, ∀ γ > 0,
      (∀ t ∈ Icc (0 : ℝ) 1, 2 * (1 - t) + γ ≤ ldBudget strength ν t ∧
        (strength < lambdaSpectral → 4 * (1 - t) + γ < ldBudget strength ν t)) →
      ∀ C : ℝ → ℝ, (∀ ε ∈ Ioo (0 : ℝ) 1, (tuning ν γ ε).Tuned (C ε)) →
        FixedMassInputs model C) :
    ∃ (ν γ : ℝ) (C : ℝ → ℝ), ν ∈ Ioo 0 1 ∧ 0 < γ ∧
      (∀ t ∈ Icc (0 : ℝ) 1, 2 * (1 - t) + γ ≤ ldBudget strength ν t ∧
        (strength < lambdaSpectral → 4 * (1 - t) + γ < ldBudget strength ν t)) ∧
      (∀ ε ∈ Ioo (0 : ℝ) 1, (tuning ν γ ε).Tuned (C ε)) ∧
      (∀ ε ∈ Ioo (0 : ℝ) 1, ∀ᵐ ω ∂(P : Measure Ω),
        IsDomainInverse (fixedMassOperator m strength ε (C ε) (model.mollifiedNoise ε ω))
          (model.realInverse C ε ω)) ∧
      ConvergesInLaw P cutoffFilter (model.measurable_observed C) model.measurable_limit := by
  obtain ⟨ν, hν, γ, hγ, hBudget⟩ := exists_common_budget hstrength hcrit
  choose C hC using fun ε : ℝ ↦ (tuning ν γ ε).exists_tuned
  have hCT : ∀ ε ∈ Ioo (0 : ℝ) 1, (tuning ν γ ε).Tuned (C ε) := fun ε _ ↦ hC ε
  have h := inputs ν hν γ hγ hBudget C hCT
  refine ⟨ν, γ, C, hν, hγ, hBudget, hCT, h.inverse, ?_⟩
  apply joint_law_of_positive_probes model.continuous_coordinate model.injective_coordinate
    h.compact h.finite (fun n j a _ ↦ model.limit_exp_moments hstrength hcrit n j a)
  intro n t ht
  rw [model.limit_phase t hstrength hcrit]
  exact (h.phases n t ht).tendsto

/-- The microscopic operator with cutoff `ε = exp (-L)`, using a
counterterm in the same cutoff convention as `fixed_mass_joint_limit`. -/
def PhysicalLawData.operatorAtLogCutoff (C : ℝ → ℝ) (L : ℝ) (ω : Ω) :
    UnitTorusDomain →ₗ[ℂ] UnitTorusL2 :=
  let ε := Real.exp (-L)
  fixedMassOperator m strength ε (C ε) (model.mollifiedNoise ε ω)

def formLowerBound (A : UnitTorusDomain →ₗ[ℂ] UnitTorusL2) (c : ℝ) : Prop :=
  ∀ f : UnitTorusDomain, c * ‖(f : UnitTorusL2)‖ ^ 2 ≤ (⟪(f : UnitTorusL2), A f⟫_ℂ).re

omit [T2Space E] in
/-- Both parts of Corollary 9.1 for any fixed choice of counterterm
satisfying the spectral inputs, in particular the choice from the joint
limit when those inputs are supplied for it. -/
theorem fixed_mass_spectrum (C : ℝ → ℝ)
    (eigenvaluesBelow : (UnitTorusDomain →ₗ[ℂ] UnitTorusL2) → ℝ → ℕ)
    (positive : strength < lambdaSpectral →
      PositiveSpectrumInput (P : Measure Ω) model.operatorAtLogCutoff C formLowerBound)
    (negative : lambdaSpectral < strength → ∀ θ ∈ Ioo (0 : ℝ) (4 - sobolevSq / (2 * strength ^ 2)),
      NegativeSpectrumInput (P : Measure Ω) model.operatorAtLogCutoff C eigenvaluesBelow θ) :
    (strength < lambdaSpectral → ∃ c > (0 : ℝ),
      Tendsto (fun L ↦ (P : Measure Ω).real
        {ω | formLowerBound (model.operatorAtLogCutoff C L ω) c}) atTop (𝓝 1)) ∧
    (lambdaSpectral < strength → ∀ θ ∈ Ioo (0 : ℝ) (4 - sobolevSq / (2 * strength ^ 2)),
      ∃ c > (0 : ℝ), Tendsto (fun L ↦ (P : Measure Ω).real
        {ω | ⌊Real.exp (θ * L)⌋₊ ≤ eigenvaluesBelow (model.operatorAtLogCutoff C L ω)
          (-c * Real.exp (2 * L))}) atTop (𝓝 1)) :=
  ⟨fun h ↦ positive_spectrum_with_high_probability (positive h),
    fun h θ hθ ↦ negative_spectrum_with_high_probability hθ.1 (negative h θ hθ)⟩

end Physical

end FixedMass
