import Critical.ContactFourier
import FixedMass.PhysicalHeatModePairing

/-! Reserve a positive isotropic heat time on each endpoint of an
anisotropic heat sandwich. An optional extra factor remains on the
external Fourier tests for the connected correlations. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Contact
open PAM4D FixedMass MeasureTheory Modes Readout RealAxis RealAxis.HeatSymbol Stay Filter
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000

variable {Ω : Type*} [MeasurableSpace Ω] {δ : ℝ} (y : Contact Ω δ)
  (Q : ProbabilityMeasure Ω) (b : Source Q y.d y.S)

def strip := y.S / 16
theorem strip_pos : 0 < y.strip := div_pos y.positive (by norm_num)

def remainder (c : ℝ) (k : Grid 4) :=
  Real.exp (y.strip*frequency k + c*y.S*y.a.ω k - y.S/2*y.a.ω k) /
    cutoffGreenSymbol y.S (y.a.ω k)

theorem remainder_bound {c : ℝ} (hc : c ≤ 1/4) (k : Grid 4) :
    ‖(y.remainder c k : ℂ)‖ ≤ (y.S/8)⁻¹ := by
  have hs := y.positive
  have ht : 0 < y.S/8 := by positivity
  have hp := y.a.pos k
  have h₁ := cutoffGreenSymbol_pos hs hp
  have h₂ := cutoffGreenSymbol_pos ht hp
  have h₃ : cutoffGreenSymbol (y.S/8) (y.a.ω k) ≤ cutoffGreenSymbol y.S (y.a.ω k) := by
    unfold cutoffGreenSymbol
    apply div_le_div_of_nonneg_right _ hp.le
    apply sub_le_sub_left
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [hs]) hp.le)
  have he : y.strip*frequency k + c*y.S*y.a.ω k - y.S/2*y.a.ω k ≤
      -(y.S/8)*y.a.ω k := by
    have h : 1 + frequency k ≤ 2*y.a.ω k := y.a.lower k
    unfold strip
    linarith only [mul_le_mul_of_nonneg_left h hs.le,
      mul_le_mul_of_nonneg_right hc (mul_pos hs hp).le,hs]
  rw [Complex.norm_real,remainder,Real.norm_of_nonneg (by positivity)]
  refine (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr he) h₁.le).trans ?_
  refine (div_le_div_of_nonneg_left (Real.exp_pos _).le h₂ h₃).trans ?_
  change freeHeatSymbol (y.S/8) (y.a.ω k) / _ ≤ _
  refine le_trans (b := correctionSymbol (y.S/8) (y.a.ω k)) ?_
    (correctionSymbol_le_inv_time ht hp)
  exact (div_eq_iff h₂.ne').mpr (by rw [mul_comm,cutoffGreenSymbol_mul_correctionSymbol ht hp]) |>.le

def reserved {c : ℝ} (hc : c ≤ 1/4) : UnitTorusOperator :=
  torusFourierMultiplier _ (inv_nonneg.mpr (div_nonneg y.positive.le (by norm_num)))
    (y.remainder_bound hc)

theorem strip_symbol (k : Grid 4) :
    torusHeatSymbol 1 y.strip k = (Real.exp (-y.strip*frequency k) : ℂ) := by
  rw [torusHeatSymbol,Complex.ofReal_exp]
  change Complex.exp _ = Complex.exp (↑(-y.strip*squareSum (periodicFrequency 1 k)))
  push_cast
  rw [neg_mul]

theorem symbol_split (c : ℝ) (k : Grid 4) :
    ((Real.exp (-c*y.S*y.a.ω k) : ℝ):ℂ) * torusHeatSymbol 1 y.strip k *
      (y.remainder c k : ℂ) = (y.a.bridge y.s k:ℂ) := by
  rw [y.strip_symbol,← Complex.ofReal_mul,← Complex.ofReal_mul]
  unfold remainder bridge freeHeatSymbol
  rw [← mul_div_assoc,← Real.exp_add,← Real.exp_add]
  rw [show -c*y.S*y.a.ω k + -y.strip*frequency k +
    (y.strip*frequency k + c*y.S*y.a.ω k - y.S/2*y.a.ω k) = -(y.S/2)*y.a.ω k by ring]
  rfl

end Critical.Trajectory.FirstContact.Contact
