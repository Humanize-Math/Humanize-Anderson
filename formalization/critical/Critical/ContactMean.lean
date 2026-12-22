import Critical.ContactSlice
import Critical.AlarmRealVector

/-! Recover the kernel of the mean from the unsmoothed resolvent.
The scalar pairing used below requires no choice of eigenvectors. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Contact
open PAM4D FixedMass MeasureTheory Modes Readout RealAxis RealAxis.HeatSymbol Stay Filter
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000

variable {Ω : Type*} [MeasurableSpace Ω] {δ : ℝ} (y : Contact Ω δ)
  (Q : ProbabilityMeasure Ω) (b : Source Q y.d y.S)

def meanCore : UnitTorusOperator :=
  let B := y.reserved (by norm_num : (0:ℝ) ≤ 1/4)
  B * (y.rawSource Q b).M * B

def expected (z : UnitTorus × UnitTorus) :=
  physicalHeatSmoothedKernel y.strip_pos (y.meanCore Q b) z

theorem expected_continuous : Continuous (y.expected Q b) :=
  continuous_physicalHeatSmoothedKernel _ _

theorem expected_formula (k : Grid 4) :
    b.μ k = (∫ z, (conj (torusOperatorModeFn 1 k z.1) * torusOperatorModeFn 1 k z.2) *
      y.expected Q b z ∂(volume : Measure UnitTorus).prod volume).re := by
  let T := torusFourierHeat (L := 1) y.strip y.strip_pos.le
  let V := y.meanCore Q b
  have he : b.M = T * V * T := by
    obtain ⟨hl,hr⟩ := y.full_smoothing
    let B := y.reserved (by norm_num : (0:ℝ) ≤ 1/4)
    change b.M = T * (B * (y.rawSource Q b).M * B) * T
    unfold B T
    rw [← mul_assoc,← mul_assoc,hl,mul_assoc _ (y.reserved _) _,hr,y.mean_factor Q b]
  unfold expected
  rw [integral_physicalHeatSmoothedKernel_modePairing,Source.μ,he]
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply]
  unfold T
  rw [← torusFourierHeat_inner_symmetric y.strip_pos.le,torusFourierHeat_apply_unit_mode,
    map_smul,inner_smul_left,inner_smul_right]
  simp only [torusOperatorKernelCoeff,V,Complex.star_def,mul_assoc]

end Critical.Trajectory.FirstContact.Contact
