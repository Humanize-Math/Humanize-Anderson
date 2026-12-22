import Critical.ShortRunPass
import Critical.JointOffGaussianLink

/-! Exact peeling of the anisotropic test. Both factors which remain
after removing ordinary heat time w²/16 are Gaussian rows. -/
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

variable {G : KineticMatrix} (hG : matrixCube G (1/8)) {r : ℝ}

def row (hG : matrixCube G (1/8)) (r : ℝ) (x : UnitTorus) : UnitTorusL2 :=
  let l := Real.log r
  (((2*radiusTime l)⁻¹:ℝ):ℂ) • Force.T l (Force.residual (matrixHeat G hG) l (Force.H l x))

theorem value (hr : 0 < r) (x : UnitTorus) :
    ∀ᵐ y ∂μ₀, row hG r x y = Symbol.kernel (Gaussian.profile G r) (y,x) := by
  let l := Real.log r
  let u := Force.residual (matrixHeat G hG) l (Force.H l x)
  filter_upwards [Lp.coeFn_smul (((2*radiusTime l)⁻¹:ℝ):ℂ) (Force.T l u),Force.h_ae l u]
    with y hy hh
  change ((((2*radiusTime l)⁻¹:ℝ):ℂ) • Force.T l u : UnitTorusL2) y = _
  rw [hy,Pi.smul_apply,smul_eq_mul,hh]
  change (((2*radiusTime l)⁻¹:ℝ):ℂ) * Force.kernel (matrixHeat G hG) l (y,x) = _
  have hn : 0 < 2*radiusTime l := mul_pos zero_lt_two (Mass.pos l)
  rw [Gaussian.identity,Complex.ofReal_inv,inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hn.ne'),
    show Real.exp l = r from Real.exp_log hr]

theorem row_coeff (hr : 0 < r) (x : UnitTorus) (k : Grid 4) :
    (torusOperatorFourierBasis 1).repr (row hG r x) k =
      Gaussian.profile G r k * conj (torusOperatorModeFn 1 k x) := by
  let l := Real.log r
  have ht : radiusTime l = r^2 := by rw [radiusTime,show Real.exp l = r from Real.exp_log hr]
  have hn : 0 < 2*r^2 := by positivity
  rw [row,map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,← coeff_eq,Force.T,
    coeff_heat (Force.eighth l),coeff_eq,Force.residual,torusFourierMultiplier_repr,
    HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply,← inner_conj_symm,
    Force.H,Gaussian.heat_coeff,map_mul,Complex.conj_ofReal,Force.residualSymbol]
  simp only [← mul_assoc,← Complex.ofReal_mul,Gaussian.profile,ht,matrixHeat]
  congr 2
  rw [ht,mul_assoc _ 2 (r^2),mul_right_comm _ _ (2*r^2),inv_mul_cancel₀ hn.ne',one_mul,
    ← Real.exp_add,← Real.exp_add]
  ring_nf

theorem probe_row (x : UnitTorus) : probe hw z x = row z.cube (w/2) x := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [probe,tailHeat,torusFourierMultiplier_repr,row_coeff z.cube (half_pos hw),
    HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply,← inner_conj_symm,
    Gaussian.heat_coeff,map_mul,Complex.conj_ofReal,← mul_assoc,← Complex.ofReal_mul,leftover,
    ← Real.exp_add,Gaussian.profile]
  simp only [smoothingTime,HeatVectors.a,matrixHeat]
  ring_nf

theorem sensor_heat (x : UnitTorus) : sensor hw z x = heatStep hw (probe hw z x) := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [sensor,probe,heatStep,tailHeat,torusFourierMultiplier_repr,torusFourierHeat_repr,
    torusFourierHeat_repr,torusFourierMultiplier_repr,mul_left_comm]

end Probe
end Critical.ShortTest.ShortAt
