import PaperAlignment.PoleSeries
import PaperAlignment.PoleIntegral

/-! The fixed-cutoff pole remark in §1. The two parts of the real
quadratic form have infinite integrals, for each nonzero deterministic
vector. In particular there is no integrability assumption on an inverse. -/
noncomputable section
namespace Critical.Poles
open PAM4D FixedMass MeasureTheory Filter Topology ProbabilityTheory Resampling
open scoped ENNReal FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable (i : Cutoff) (c : ℝ) (f : UnitTorusL2)

private def value (U : FieldSample) :=
  (⟪f, fixedMassInverseVersion 1 zero_lt_one i.strength i.ε (c-1) U f⟫_ℂ).re

private theorem measurable_value : Measurable (value i c f) := by
  have hh : Continuous (fun A : UnitTorusOperator => ⟪f,A f⟫_ℂ) := by fun_prop
  exact Complex.continuous_re.measurable.comp <| hh.measurable.comp
    (measurable_fixedMassInverseVersion 1 zero_lt_one i.strength i.ε (c-1))

private theorem conditional {r : FieldSample} (hr : ∀ x, conj (r x) = r x)
    (b : Elliptic.Basis i r) (hf : f ≠ 0) :
    (∫⁻ z : ℝ, ENNReal.ofReal (value i c f (r + ContinuousMap.const UnitTorus (z : ℂ)))
        ∂gaussianReal 0 1) = ⊤ ∧
    (∫⁻ z : ℝ, ENNReal.ofReal (-value i c f (r + ContinuousMap.const UnitTorus (z : ℂ)))
        ∂gaussianReal 0 1) = ⊤ := by
  classical
  letI : NoAtoms (gaussianReal 0 1) := by
    rw [← uvNormalMeasure_eq_gaussian]
    exact normalMeasure_noAtoms
  let g := coupling i.strength i.ε
  have hg : 0 < g := div_pos i.coupling_pos (Real.sqrt_pos.mpr i.length_pos)
  let U := fun z : ℝ => r + ContinuousMap.const UnitTorus (z : ℂ)
  have hc : Continuous U := continuous_const.add continuous_unitTorusConstantNoise
  let S := {z : ℝ | ¬IsUnit (fixedMassFactor 1 zero_lt_one i.strength i.ε (c-1) (U z))}
  have hS : S.Countable :=
    fixedMassConstantPoles_countable 1 zero_lt_one i.strength i.ε (c-1) r hr hg.ne'
  obtain ⟨t,a,C,ha,h⟩ := residue b f hf c
  let q := S.piecewise (fun z => a/(t-g*z)) (fun z => value i c f (U z))
  have hm : Measurable q := Measurable.piecewise hS.measurableSet
    (measurable_const.div (measurable_const.sub (measurable_const.mul measurable_id)))
    ((measurable_value i c f).comp hc.measurable)
  have he : ∀ᵐ z ∂gaussianReal 0 1, value i c f (U z) = q z := by
    have hu : ∀ᵐ z ∂gaussianReal 0 1, z ∉ S := by
      simpa only [ae_iff,not_not] using hS.measure_zero (gaussianReal 0 1)
    exact hu.mono fun z hz => by simp [q,hz]
  have hp : ∀ᶠ z in 𝓝[≠] (t / g), |q z - a / (t - g*z)| ≤ |C| := by
    filter_upwards [h.filter_mono nhdsWithin_le_nhds] with z hz
    by_cases hmem : z ∈ S
    · simp [q,hmem]
    have hu : IsUnit (fixedMassFactor 1 zero_lt_one i.strength i.ε (c-1) (U z)) :=
      not_not.mp hmem
    rw [show q z = value i c f (U z) by simp [q,hmem]]
    exact (hz _ (fixedMassInverseVersion_isDomainInverse 1 zero_lt_one
      i.strength i.ε (c-1) (U z) hu)).trans (le_abs_self C)
  obtain ⟨h₁,h₂⟩ := gaussian_singularity hm ha hg hp
  exact ⟨(lintegral_congr_ae (he.mono fun _ he' => congrArg ENNReal.ofReal he')).trans h₁,
    (lintegral_congr_ae (he.mono fun _ he' => congrArg (fun x => ENNReal.ofReal (-x)) he')).trans h₂⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

private theorem transfer (F : ℝ → ℝ≥0∞) (hm : Measurable F)
    (h : ∀ ω, (∫⁻ z, F (value i c f (field φ W i (ω,z))) ∂gaussianReal 0 1) = ⊤) :
    (∫⁻ ω, F (⟪f,inverse φ W i c ω f⟫_ℂ).re ∂(P : Measure Ω)) = ⊤ := by
  let G := fun U => F (value i c f U)
  have hG : Measurable G := hm.comp (measurable_value i c f)
  change (∫⁻ ω, G (φ.sample W i.ε ω) ∂(P : Measure Ω)) = ⊤
  rw [← lintegral_map hG (φ.measurable_sample W i.ε), ← field_law φ W i,
    lintegral_map hG (field_measurable φ W i)]
  exact (lintegral_prod (μ := (P : Measure Ω)) (ν := gaussianReal 0 1)
    (fun x => G (field φ W i x)) (hG.comp (field_measurable φ W i)).aemeasurable).trans (by
      simp only [G,h,lintegral_const,measure_univ,mul_one])

/-- At every deterministic mass and cutoff, for each nonzero L² vector.
For real vectors the real part is the real quadratic form in §1. -/
theorem both_parts_infinite (hf : f ≠ 0) :
    (∫⁻ ω, ENNReal.ofReal (⟪f,inverse φ W i c ω f⟫_ℂ).re ∂(P : Measure Ω)) = ⊤ ∧
    (∫⁻ ω, ENNReal.ofReal (-(⟪f,inverse φ W i c ω f⟫_ℂ).re) ∂(P : Measure Ω)) = ⊤ := by
  have hr (ω : Ω) (x) : conj (residual φ W i ω x) = residual φ W i ω x := by
    apply Complex.conj_eq_iff_im.mpr
    simp [residual,φ.sample_real W i.ε]
  have h (ω : Ω) := conditional i c f (hr ω) ((TerminalSpectrum.selected φ W i).basis ω) hf
  exact ⟨transfer i c f φ W ENNReal.ofReal measurable_id.ennreal_ofReal (fun ω => (h ω).1),
    transfer i c f φ W (fun x => ENNReal.ofReal (-x)) measurable_id.neg.ennreal_ofReal
      (fun ω => (h ω).2)⟩

#print axioms Critical.Poles.both_parts_infinite
end Critical.Poles
