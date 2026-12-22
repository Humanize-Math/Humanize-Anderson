import Critical.TransitTangentResolve
import Critical.TransitLensRoom
import Critical.MeterChord

noncomputable section
namespace Critical.Shield.Method.Vary.Lens
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open Trajectory.FirstContact RealAxis.HeatSymbol
open scoped FixedMass NNReal InnerProductSpace
local instance transitTangentTestInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 820000


open scoped ComplexConjugate ContDiff

def image : Operator →L[ℝ] Fourier where
  toFun R := realPart (kernel16 R)
  map_add' X Y := by
    ext k
    simp only [lp.coeFn_add,Pi.add_apply,realPart_apply,kernel16_apply,
      torusOperatorKernelCoeff,ContinuousLinearMap.add_apply,inner_add_right,mul_add,map_add]
    ring
  map_smul' x X := by
    ext k
    simp only [lp.coeFn_smul,Pi.smul_apply,realPart_apply,kernel16_apply,
      torusOperatorKernelCoeff,ContinuousLinearMap.smul_apply,← Complex.coe_smul,
      inner_smul_right,smul_eq_mul,map_mul,Complex.conj_ofReal,RingHom.id_apply]
    ring
  cont := realPart_lipschitz.continuous.comp kernel16_continuous

def scalar (σ : ℝ) (f : Fourier → ℝ) (u : Triple) := f (image (response σ u))

variable {Y : Type} [MeasurableSpace Y] {β σ Z : ℝ} (d : Contact Y β) (z : Y)
  {f : Fourier → ℝ}

theorem scalar_eq (hσ : 0 < σ) (f : Fourier → ℝ) :
    scalar σ f (triple d z) = f (realPart (kernel16 (d.d.atDamping σ z))) := by
  rw [scalar,← (damp_spec d z hσ).2]
  rfl

theorem scalar_smooth (hσ : 0 < σ) (hf : RealAxis.Controlled Z f) :
    ContDiffAt ℝ 1 (scalar σ f) (triple d z) := by
  have hh : ContDiff ℝ 1 f := hf.smooth.of_le (by simp)
  have he : ContDiff ℝ 1 image := image.contDiff
  exact hh.contDiffAt.comp _ (he.contDiffAt.comp _ (response_smooth d z hσ))

theorem scalar_chord (hσ : 0 < σ) (hf : RealAxis.Controlled Z f)
    {θ : ℕ → ℝ} {a b : ℕ → Contact Y β} {v : Triple}
    (h : Chord θ (fun n => triple (a n) z) (fun n => triple (b n) z) (triple d z) v) :
    Chord θ (fun n => f (realPart (kernel16 ((a n).d.atDamping σ z))))
      (fun n => f (realPart (kernel16 ((b n).d.atDamping σ z))))
      (f (realPart (kernel16 (d.d.atDamping σ z))))
      (fderiv ℝ (scalar σ f) (triple d z) v) := by
  simpa only [scalar_eq _ _ hσ] using h.map ((scalar_smooth d z hσ hf).hasStrictFDerivAt le_rfl)

end Critical.Shield.Method.Vary.Lens
