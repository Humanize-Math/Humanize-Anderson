import Critical.ShortProbeGaussian

/-! The second external test, namely the free solution ψ, is
represented by a Gaussian at radius √(5/4) w. The matrix in this
representation stays inside the same kinetic cube. -/
noncomputable section
namespace Critical.ShortTest.ShortAt
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Alarm Filter HeatVectors
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

namespace Probe
open Shield.Alarm.Mass
open Shield.Alarm.OffBall

local notation "μ₀" => (volume : Measure UnitTorus)
variable {w : ℝ} (hw : 0 < w) (z : Record.Box)

def blend (z : Record.Box) : KineticMatrix :=
  (4/5:ℝ) • z.matrix + (1/5:ℝ) • (1:KineticMatrix)

theorem blend_cube : matrixCube (blend z) (1/8) := by
  intro i j
  have he : blend z i j - (1:KineticMatrix) i j =
      (4/5)*(z.matrix i j - (1:KineticMatrix) i j) := by
    simp only [blend,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    ring
  rw [he,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4/5)]
  linarith only [z.cube i j]

theorem blend_symbol (k : Grid 4) :
    matrixSymbol (blend z) k = (4/5)*matrixSymbol z.matrix k+(1/5)*(1+frequency k) := by
  let p := periodicFrequency 1 k
  have he : matrixForm (blend z) p =
      (4/5)*matrixForm z.matrix p + (1/5)*matrixForm 1 p := by
    simp only [matrixForm,blend,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
      add_mul,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]
  rw [matrixForm_one] at he
  change 1 + matrixForm (blend z) p =
    4/5*(1+matrixForm z.matrix p)+1/5*(1+squareSum p)
  rw [he]
  ring

def span (w : ℝ) := Real.sqrt (5*w^2/4)

include hw in
theorem span_pos : 0 < span w := by unfold span; positivity

theorem span_sq (w : ℝ) : span w^2 = 5*w^2/4 := Real.sq_sqrt (by positivity)

def source (w : ℝ) (z : Record.Box) : UnitTorusL2 :=
  ((w^2*Real.exp (span w^2) : ℝ):ℂ) • row (blend_cube z) (span w) 0

theorem solution (h₁ : w ≤ 1) : ψ hw h₁ z = heatStep hw (source w z) := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  have h₀ : torusOperatorModeFn 1 k 0 = 1 := by simp [torusOperatorModeFn]
  rw [ψ_repr,heatStep,← coeff_eq,coeff_heat (smoothing_pos hw),source,coeff_eq,map_smul,
    lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,row_coeff _ (span_pos hw),h₀,map_one,mul_one,
    Gaussian.profile,← Complex.ofReal_mul,← Complex.ofReal_mul]
  congr 1
  rw [blend_symbol,span_sq,mul_assoc,mul_left_comm _ (w^2),← Real.exp_add,← Real.exp_add]
  unfold smoothingTime
  ring_nf

end Probe
end Critical.ShortTest.ShortAt
