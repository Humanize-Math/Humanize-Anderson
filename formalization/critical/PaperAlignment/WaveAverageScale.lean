import PaperAlignment.WaveAverageKernel
import Critical.ContactReality

/-! Smoothing at the recorded kinetic matrix. The screening symbol in
the short resolvent is independent and can be evaluated at I. -/
noncomputable section
namespace Critical.Waves
namespace Kernel
open PAM4D FixedMass MeasureTheory Filter Stay.Source.EndpointKernel
open scoped FixedMass ComplexConjugate InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

open Trajectory.FirstContact Trajectory.FirstContact.Contact Modes Readout
open Stay RealAxis RealAxis.HeatSymbol
attribute [local instance] Critical.fourier_separable
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local notation "νₑ" => endpointVolume
local notation "ρ₂" => (endpointVolume.prod endpointVolume)
variable {Ω : Type*} [MeasurableSpace Ω] {δ : ℝ} {Q : ProbabilityMeasure Ω}
  {n : ℕ} (y : Contact Ω δ)
local notation "μ₀" => (Q : Measure Ω)

structure Width (y : Contact Ω δ) where
  G : KineticMatrix
  cube : matrixCube G (1/8)
  t : ℝ
  pos : 0 < t
  upper : t ≤ y.S

namespace Width
variable {y} (w : Width y)

def shape (p : Grid 4) := matrixForm w.G (periodicFrequency 1 p)
def multiplier (p : Grid 4) := Real.exp (-w.t * w.shape p)
def undo (p : Grid 4) := Real.exp (w.t * w.shape p)

theorem shape_lower (p : Grid 4) : frequency p / 2 ≤ w.shape p :=
  (w.cube.elliptic _).1

theorem shape_upper (p : Grid 4) : w.shape p ≤ 3/2 * frequency p :=
  (w.cube.elliptic _).2

theorem shape_zero : w.shape 0 = 0 := by
  simp [shape,matrixForm,periodicFrequency,gridPoint]

theorem shape_even (p : Grid 4) : w.shape (-p) = w.shape p := by
  simp only [shape,matrixForm,periodicFrequency,gridPoint,Pi.neg_apply,Int.cast_neg,
    mul_neg,neg_mul,neg_neg]

theorem multiplier_zero : w.multiplier 0 = 1 := by simp [multiplier,w.shape_zero]
theorem multiplier_even (p : Grid 4) : w.multiplier (-p) = w.multiplier p := by
  rw [multiplier,multiplier,w.shape_even]

theorem undo_mul (p : Grid 4) : w.undo p * w.multiplier p = 1 := by
  rw [undo,multiplier,← Real.exp_add,neg_mul,add_neg_cancel,Real.exp_zero]

def strip := w.t / 8

theorem strip_pos : 0 < w.strip := div_pos w.pos (by norm_num)

def quotient (p : Grid 4) :=
  Real.exp (w.strip*frequency p - w.t*w.shape p) / cutoffGreenSymbol y.S (y.a.ω p)

theorem quotient_le (p : Grid 4) :
    ‖(w.quotient p : ℂ)‖ ≤ Real.exp w.strip * (w.strip)⁻¹ := by
  have hs := y.positive
  have ht := w.strip_pos
  have hp := y.a.pos p
  have h₁ := cutoffGreenSymbol_pos hs hp
  have h₂ := cutoffGreenSymbol_pos ht hp
  have hw : w.strip ≤ y.S := by unfold strip; linarith only [hs,w.upper]
  have h₃ : cutoffGreenSymbol w.strip (y.a.ω p) ≤ cutoffGreenSymbol y.S (y.a.ω p) := by
    unfold cutoffGreenSymbol
    apply div_le_div_of_nonneg_right _ hp.le
    apply sub_le_sub_left
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [hw]) hp.le)
  have he : w.strip*frequency p - w.t*w.shape p ≤ w.strip + (-w.strip)*y.a.ω p := by
    have h₄ : 0 ≤ frequency p := Finset.sum_nonneg fun _ _ => sq_nonneg _
    unfold strip
    linarith only [mul_le_mul_of_nonneg_left (w.shape_lower p) w.pos.le,
      mul_le_mul_of_nonneg_left (y.a.upper p) w.pos.le,mul_nonneg w.pos.le h₄]
  rw [Complex.norm_real,quotient,Real.norm_of_nonneg (by positivity)]
  refine (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr he) h₁.le).trans ?_
  refine (div_le_div_of_nonneg_left (Real.exp_pos _).le h₂ h₃).trans ?_
  rw [Real.exp_add,mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  change freeHeatSymbol w.strip (y.a.ω p) / _ ≤ _
  refine le_trans (b := correctionSymbol w.strip (y.a.ω p)) ?_
    (correctionSymbol_le_inv_time ht hp)
  exact (div_eq_iff h₂.ne').mpr (by rw [mul_comm,cutoffGreenSymbol_mul_correctionSymbol ht hp]) |>.le

def split : UnitTorusOperator :=
  torusFourierMultiplier _ (mul_nonneg (Real.exp_pos _).le (inv_nonneg.mpr w.strip_pos.le))
    w.quotient_le

theorem split_identity (p : Grid 4) :
    torusHeatSymbol 1 w.strip p * (w.quotient p : ℂ) * (cutoffGreenSymbol y.S (y.a.ω p):ℂ) =
    (w.multiplier p:ℂ) := by
  have he : torusHeatSymbol 1 w.strip p = (Real.exp (-w.strip*frequency p) : ℂ) := by
    rw [torusHeatSymbol,Complex.ofReal_exp]
    change Complex.exp _ = Complex.exp (↑(-w.strip*squareSum (periodicFrequency 1 p)))
    push_cast
    rw [neg_mul]
  rw [he,← Complex.ofReal_mul,← Complex.ofReal_mul,quotient,mul_assoc,
    div_mul_cancel₀ _ (cutoffGreenSymbol_pos y.positive (y.a.pos p)).ne',← Real.exp_add,
    show -w.strip*frequency p+(w.strip*frequency p - w.t*w.shape p) =
      -w.t*w.shape p by ring]
  rfl
end Width

end Kernel
end Critical.Waves
end
