import PaperAlignment.AmplitudeMatrix
import PaperAlignment.UnitDamping

/-! The operator, the inverse, and the unscaled corrections. -/
noncomputable section
namespace Critical.Amplitude
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 760000

variable {d c g q : ℝ}
open Shield.Method Collar.Units

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) (i : Cutoff) (c : ℝ)
  (hd : 0 < d) (hG : matrixCube (principal d) (1/8))

theorem bare_amplitude (z : Ω) :
    matrixHamiltonian W φ (cutoff i hd) (d*c) (principal d) hG z =
      (d:ℂ) • fixedMassOperator 1 i.strength i.ε (c-1) (φ.sample W i.ε z) := by
  ext u : 1
  change (matrixKinetic (principal d) hG).D u +
    fixedMassPerturbation (cutoff i hd).strength (cutoff i hd).ε (d*c-1) (φ.sample W i.ε z) u =
    (d:ℂ) • fixedMassOperator 1 i.strength i.ε (c-1) (φ.sample W i.ε z) u
  rw [fixedMassOperator_eq_bare_add_bounded,principal_shift]
  simp only [fixedMassPerturbation,torusScaledNoiseOperator,cutoff_coupling,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,
    Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one]
  module

theorem corrected_amplitude (z : Ω) (T : UnitTorusOperator) :
    matrixHamiltonian W φ (cutoff i hd) (d*c) (principal d) hG z +
        T.toLinearMap.comp UnitTorusDomain.subtype =
      (d:ℂ) • fixedMassOperator 1 i.strength i.ε (c-1) (φ.sample W i.ε z) +
        T.toLinearMap.comp UnitTorusDomain.subtype := by
  rw [bare_amplitude]

theorem inverse_amplitude :
    ∀ᵐ z ∂(P : Measure Ω),
      IsDomainInverse (matrixHamiltonian W φ (cutoff i hd) (d*c) (principal d) hG z)
        (pull d (inverse φ W i c z)) := by
  filter_upwards [inverse_valid φ W i c] with z hz
  rw [bare_amplitude]
  exact rescale_inverse hd hz

#print axioms bare_amplitude
#print axioms inverse_amplitude
end Critical.Amplitude
