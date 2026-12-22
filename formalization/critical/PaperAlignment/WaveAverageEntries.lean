import PaperAlignment.WaveAveragePairs
import PaperAlignment.WaveAverageCenter

/-! The random variables are matrix entries of the unsmoothed field.
The cosine pairs the positive and negative modes; reality of the
screened model eliminates the imaginary part sample by sample. -/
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

open Seed

def Z (k : WaveIndex n) (ω : Ω) : ℝ :=
  (⟪cosine (momentum k), y.field ω zeroMode⟫_ℂ).re

def U (p : Grid 4) (ω : Ω) : ℝ :=
  (⟪torusOperatorMode 1 p, y.field ω (torusOperatorMode 1 p)⟫_ℂ).re

def centeredU (Q : ProbabilityMeasure Ω) (p : Grid 4) (ω : Ω) : ℝ :=
  U y p ω - ∫ x, U y p x ∂(Q : Measure Ω)

theorem zero_real : unitTorusL2Conjugation zeroMode = zeroMode := by
  rw [zeroMode,unitTorusL2Conjugation_mode,neg_zero]

theorem cos_real (p : Grid 4) : unitTorusL2Conjugation (cosine p) = cosine p := by
  rw [cosine,map_smul,map_add,unitTorusL2Conjugation_mode,unitTorusL2Conjugation_mode,
    neg_neg,add_comm]

theorem real_pair {T : UnitTorusOperator} (hT : PreservesReal T)
    {f : UnitTorusL2} (hf : unitTorusL2Conjugation f = f) :
    ((⟪f,T zeroMode⟫_ℂ).re : ℂ) = ⟪f,T zeroMode⟫_ℂ := by
  apply Complex.conj_eq_iff_re.mp
  rw [← inner_unitTorusL2Conjugation,hf,hT,zero_real]

namespace Width
variable {y} (w : Width y) (hr : ∀ ω, PreservesReal (y.field ω))
include hr

theorem raw_zero : Represents νₑ w.raw (U y 0) (fun _ => 1) := by
  intro ω
  rw [show ((U y 0 ω):ℂ) = ⟪zeroMode,y.field ω zeroMode⟫_ℂ from real_pair (hr ω) zero_real]
  have hh (x : UnitTorus) : mode 0 x = 1 := by simp [mode,torusOperatorModeFn]
  simpa only [hh,map_one,w.multiplier_zero,Complex.ofReal_one,one_mul] using
    (w.raw_constant ω 0).symm

end Width

end Kernel
end Critical.Waves
end
