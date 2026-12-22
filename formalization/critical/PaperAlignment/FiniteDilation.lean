import PaperAlignment.FiniteBubble
import Critical.LoopDilation
import PAM4D.NoisePhysicalScaling

/-! Dilation of the mollifier at all real frequencies. -/
noncomputable section
namespace Critical.TwoLoop.Return.FinitePart
open Filter MeasureTheory Set Metric PAM4D FixedMass Modes
open scoped Topology ContDiff
set_option maxHeartbeats 650000
local notation "X" => Coordinates 4
local notation "P" => ℝ × X

variable (m : UnitTorusMollifier) {T t : ℝ} {Q : Entries}


variable {a : ℝ} (ha : 0 < a)

def scaled (m : UnitTorusMollifier) {a : ℝ} (ha : 0 < a) : UnitTorusMollifier where
  φ := realMollifierDilation4 a m.φ
  radius := a * m.radius
  bound := m.bound / a ^ 4
  radius_nonneg := mul_nonneg ha.le m.radius_nonneg
  support := realMollifierDilation4_support ha m.support
  bounded := realMollifierDilation4_abs_bound ha m.bounded
  smooth := contDiff_const.mul (m.smooth.comp (contDiff_const.smul contDiff_id))
  even x := by simp only [realMollifierDilation4,smul_neg,m.even]
  nonneg x := mul_nonneg (by positivity) (m.nonneg _)
  mass := (realMollifierDilation4_integral ha _).trans m.mass

theorem scaled_transform (p : X) :
    transform (scaled m ha) p = transform m (a • p) := by
  have he (x : X) : spatialCharacter (a • p) (a⁻¹ • x) = spatialCharacter p x := by
    unfold spatialCharacter
    congr 2
    apply Finset.sum_congr rfl
    intro j _
    rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
      mul_mul_mul_comm,mul_inv_cancel₀ ha.ne',one_mul]
  have hw (x : X) : twisted (scaled m ha) p x = (((a^4)⁻¹:ℝ):ℂ) *
      twisted m (a • p) (a⁻¹ • x) := by
    simp only [twisted,scaled,realMollifierDilation4,Complex.ofReal_mul,he,mul_assoc]
  have hdim : Module.finrank ℝ X = 4 := by simp [Coordinates,Module.finrank_pi]
  unfold transform
  simp_rw [hw,integral_const_mul]
  rw [Measure.integral_comp_inv_smul_of_nonneg volume _ ha.le,hdim,
    Complex.real_smul,← mul_assoc,← Complex.ofReal_mul,inv_mul_cancel₀ (pow_ne_zero _ ha.ne'),
    Complex.ofReal_one,one_mul]

theorem scaled_spectrum (p : X) : spectrum (scaled m ha) p = spectrum m (a • p) := by
  simp only [spectrum,scaled_transform]

theorem form_scale (G : KineticMatrix) (a : ℝ) (p : X) :
    matrixForm G (a • p) = a^2 * matrixForm G p := by
  simp only [matrixForm,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

end Critical.TwoLoop.Return.FinitePart
