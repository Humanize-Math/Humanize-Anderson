import Critical.StayOuter
import FixedMass.PhysicalTerminalNoiseMode

/-! The Fourier coefficients of the actual, unclipped mollified sample. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 120000
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff)

def ξ (j : Grid 4) (x : Ω) : ℂ :=
  ⟪torusOperatorMode 1 j, torusMultiplication (φ.sample W i.ε x) oneMode⟫_ℂ

theorem ξ_integral (j : Grid 4) (x : Ω) :
    ξ φ W i j x = ∫ y, torusOperatorModeFn 1 (-j) y * ((φ.sample W i.ε x y).re : ℂ) := by
  have h := torusOperatorKernelCoeff_microscopicNoise_eq_test φ W i.ε 1 j 0 x
  simp only [Complex.ofReal_one,one_smul,one_mul,zero_sub] at h
  exact h

theorem ξ_conj (j : Grid 4) (x : Ω) : conj (ξ φ W i j x) = ξ φ W i (-j) x := by
  rw [ξ_integral,ξ_integral,← integral_conj]
  apply integral_congr_ae
  filter_upwards with y
  rw [map_mul,Complex.conj_ofReal,← torusOperatorModeFn_unit_neg]

theorem ξ_entry (j k : Grid 4) (x : Ω) :
    ⟪torusOperatorMode 1 j,torusMultiplication (φ.sample W i.ε x) (torusOperatorMode 1 k)⟫_ℂ =
      ξ φ W i (j-k) x := by
  have h := torusOperatorKernelCoeff_microscopicNoise_eq_test φ W i.ε 1 j k x
  simp only [Complex.ofReal_one,one_smul,one_mul] at h
  rw [ξ_integral,neg_sub]
  exact h

end Critical.Trajectory.FirstContact.Outer
