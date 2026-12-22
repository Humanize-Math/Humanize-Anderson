import Critical.Fourier
import Critical.Window
import Critical.Tests
import Critical.Center

/-! Section 1. The actual uncentered inverse, its law, the detector and
the finite-cutoff reference mass. -/
noncomputable section
open PAM4D FixedMass MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal InnerProductSpace FixedMass NNReal
namespace Critical
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

abbrev Law := ProbabilityMeasure Fourier

/-- Rapid decrease of the Fourier coefficients is the smoothness criterion
on the compact torus. -/
def SmoothReal (f : UnitTorusL2) : Prop :=
  (∀ᵐ x ∂(volume : Measure UnitTorus), (f x).im = 0) ∧
  ∀ n : ℕ, Summable fun k : Grid 4 =>
    (1 + frequency k) ^ n * ‖(torusOperatorFourierBasis 1).repr f k‖

/-- The subspace topology on tests comes from the operator norm. -/
def IsQuadratic (L : Fourier →L[ℝ] ℝ) : Prop :=
  ∃ (f : UnitTorusL2) (a : ℝ), SmoothReal f ∧
    ∀ R : UnitTorusOperator, L (kernel16 R) = a * (⟪f, R f⟫_ℂ).re

abbrev Test := {L : Fourier →L[ℝ] ℝ // IsQuadratic L}

def testLaw (f : Test) (μ : Law) : ProbabilityMeasure ℝ :=
  μ.map f.val.continuous.measurable.aemeasurable

def detector (x : Fourier) := ‖to94 x‖ / (1 + ‖to94 x‖)

theorem detector_cont : Continuous detector :=
  let hc : Continuous to94 := lower_continuous _
  hc.norm.div (continuous_const.add hc.norm) (fun _ => by positivity)

theorem detector_nonneg (x : Fourier) : 0 ≤ detector x := by unfold detector; positivity

theorem detector_bound (x : Fourier) : ‖detector x‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (detector_nonneg x), detector, div_le_iff₀ (by positivity)]
  linarith

theorem detector_zero (x : Fourier) : detector x = 0 ↔ x = 0 := by
  have hz : to94 0 = 0 := by
    ext k
    simp [to94, lower_apply]
  have h : to94 x = 0 ↔ x = 0 := by
    exact ⟨fun h => lower_inj (show (0:ℝ) ≤ 78 by norm_num) (h.trans hz.symm),
      fun h => h.symm ▸ hz⟩
  rw [detector, div_eq_zero_iff, or_iff_left (by positivity : 1 + ‖to94 x‖ ≠ 0), norm_eq_zero, h]

def score (μ : Law) : ℝ := ∫ x, detector x ∂(μ : Measure Fourier)

theorem score_cont : Continuous score :=
  ProbabilityMeasure.continuous_integral_boundedContinuousFunction
    (BoundedContinuousFunction.ofNormedAddCommGroup detector detector_cont 1 detector_bound)

theorem detector_integrable (μ : Law) : Integrable detector (μ : Measure Fourier) :=
  (integrable_const (1 : ℝ)).mono' detector_cont.measurable.aestronglyMeasurable
    (.of_forall detector_bound)

theorem score_ae_zero (μ : Law) (h : ¬0 < score μ) :
    ∀ᵐ x ∂(μ : Measure Fourier), x = 0 := by
  have hn : (0 : Fourier → ℝ) ≤ᵐ[(μ : Measure Fourier)] detector :=
    .of_forall detector_nonneg
  have heq : score μ = 0 := le_antisymm (le_of_not_gt h) (integral_nonneg_of_ae hn)
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hn (detector_integrable μ)).mp heq] with x hx
  exact (detector_zero x).mp hx

theorem score_positive (μ : Law) (hμ : NonGaussian testLaw μ) : 0 < score μ := by
  obtain ⟨f,hf⟩ := hμ
  by_contra h
  apply hf 0 0
  have hz : (fun x => f.val x) =ᵐ[(μ : Measure Fourier)] (fun _ => (0 : ℝ)) := by
    filter_upwards [score_ae_zero μ h] with x hx
    rw [hx, map_zero]
  rw [testLaw, ProbabilityMeasure.toMeasure_map, Measure.map_congr hz, Measure.map_const,
    measure_univ, one_smul, gaussianReal_zero_var]

/-- Escape is convergence in probability of the H⁻⁹⁴ norm, even without
integrability of the unbounded inverse. -/
theorem escape_probability {J : Type*} {l : Filter J} {μ : J → Law}
    (h : Tendsto (fun j => score (μ j)) l (𝓝 0)) {δ : ℝ} (hd : 0 < δ) :
    Tendsto (fun j => (μ j : Measure Fourier).real {x | δ ≤ ‖to94 x‖}) l (𝓝 0) := by
  let d := δ / (1 + δ)
  have hp : 0 < d := by unfold d; positivity
  have hb (j) : (μ j : Measure Fourier).real {x | δ ≤ ‖to94 x‖} ≤ score (μ j) / d := by
    have hs : {x | δ ≤ ‖to94 x‖} ⊆ {x | d ≤ detector x} := by
      intro x hx
      change δ ≤ ‖to94 x‖ at hx
      change δ / (1 + δ) ≤ ‖to94 x‖ / (1 + ‖to94 x‖)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    rw [le_div_iff₀ hp, mul_comm]
    exact (mul_le_mul_of_nonneg_left (measureReal_mono hs) hp.le).trans
      (mul_meas_ge_le_integral_of_nonneg (.of_forall detector_nonneg) (detector_integrable (μ j)) d)
  have hu := h.div_const d
  rw [zero_div] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun _ => measureReal_nonneg) hb

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

def inverse (i : Cutoff) (c : ℝ) (ω : Ω) : UnitTorusOperator :=
  fixedMassInverseVersion 1 zero_lt_one i.strength i.ε (c-1) (φ.sample W i.ε ω)

theorem inverse_valid (i : Cutoff) (c : ℝ) :
    ∀ᵐ ω ∂(P : Measure Ω), IsDomainInverse
      (fixedMassOperator 1 i.strength i.ε (c-1) (φ.sample W i.ε ω)) (inverse φ W i c ω) :=
  ae_fixedMassInverseVersion_microscopicNoise W zero_lt_one i.coupling_pos i.positive i.small
    φ.radius_nonneg (φ.smooth.of_le (by simp)) φ.support φ.bounded φ.mass
    (φ.sample W i.ε) (φ.measurable_sample W i.ε) (φ.sample_real W i.ε) (φ.sample_ae W i.positive)

def kernel (i : Cutoff) (c : ℝ) (ω : Ω) := kernel16 (inverse φ W i c ω)

theorem kernel_measurable (i : Cutoff) (c : ℝ) : Measurable (kernel φ W i c) :=
  kernel16_continuous.measurable.comp
    ((measurable_fixedMassInverseVersion 1 zero_lt_one i.strength i.ε (c-1)).comp
      (φ.measurable_sample W i.ε))

def physicalLaw (i : Cutoff) (c : ℝ) : Law :=
  P.map (kernel_measurable φ W i c).aemeasurable

theorem score_eq (i : Cutoff) (c : ℝ) :
    score (physicalLaw φ W i c) = ∫ ω, detector (kernel φ W i c ω) ∂(P : Measure Ω) :=
  integral_map (kernel_measurable φ W i c).aemeasurable
    detector_cont.measurable.aestronglyMeasurable

theorem finite_positive (i : Cutoff) (c : ℝ) : 0 < score (physicalLaw φ W i c) := by
  by_contra h
  have hz := score_ae_zero _ h
  rw [physicalLaw, ProbabilityMeasure.toMeasure_map] at hz
  obtain ⟨ω,h₁,h₂⟩ := ((inverse_valid φ W i c).and
    (ae_of_ae_map (p := fun x => x = 0) (kernel_measurable φ W i c).aemeasurable hz)).exists
  exact kernel16_ne_zero h₁ h₂

theorem kernel_continuousAt (i : Cutoff) (c : ℝ) :
    ∀ᵐ ω ∂(P : Measure Ω), ContinuousAt (fun b => kernel φ W i b ω) c := by
  filter_upwards [inverse_valid φ W i c] with ω hω
  let F := fun b : ℝ => fixedMassFactor 1 zero_lt_one i.strength i.ε (b-1) (φ.sample W i.ε ω)
  have hF : Continuous F := by
    unfold F fixedMassFactor fixedMassPerturbation
    exact continuous_const.add (((Complex.continuous_ofReal.comp
      (continuous_id.sub continuous_const)).smul continuous_const).sub continuous_const
        |>.mul continuous_const)
  have hu : IsUnit (F c) :=
    fixedMassFactor_isUnit_of_domainInverse 1 zero_lt_one i.strength i.ε (c-1) _ hω
  have hi : ContinuousAt Ring.inverse (F c) := by
    obtain ⟨v,hv⟩ := hu
    rw [← hv]
    exact NormedRing.inverse_continuousAt v
  exact kernel16_continuous.continuousAt.comp
    (continuousAt_const.mul (hi.comp hF.continuousAt))

theorem finite_continuous (i : Cutoff) : Continuous (score ∘ physicalLaw φ W i) := by
  apply continuous_iff_continuousAt.mpr
  intro c
  rw [ContinuousAt]
  simp only [Function.comp_def, score_eq]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (.of_forall fun b => (detector_cont.measurable.comp
      (kernel_measurable φ W i b)).aestronglyMeasurable)
    (.of_forall fun _ => .of_forall fun _ => detector_bound _) (integrable_const _) ?_
  filter_upwards [kernel_continuousAt φ W i c] with ω hω
  exact detector_cont.continuousAt.tendsto.comp hω

def referenceMass (i : Cutoff) : ℝ := center (score ∘ physicalLaw φ W i)

end Critical
