import PaperAlignment.WaveAverageQvariance
import PaperAlignment.WaveAverageEstimate

/-! Transfer of the identity-measurement variance estimate to the
ten entries in the kinetic reconstruction. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

open Trajectory.FirstContact
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {β : ℝ} {y : Contact (Space Ω) β}
open Waves Waves.Kernel
namespace Reference

open LinearFlow LinearFlow.Meter
variable {G₁ : KineticMatrix} {n : ℕ} (v : Reference y)
local notation "e₀" => torusOperatorMode 1

variable {Q : ProbabilityMeasure (Space Ω)}
local notation "μ₀" => (Q : Measure (Space Ω))
local notation "νₑ" => Contact.endpointVolume
local notation "ρ₂" => (Contact.endpointVolume.prod Contact.endpointVolume)
open Stay.Source.EndpointKernel
variable (ha : y.a.ω = matrixSymbol G₁) (hG : matrixCube G₁ (1/8))
  (w : Waves.Kernel.Width v.changed)
  (hs : Stay.Covariant Q v.changed.unsmoothed)
  (hr : ∀ ω, PreservesReal (v.changed.field ω))

include ha hG hr hs
theorem fixed_transfer {j k : ℕ} {p : Grid 4} {B D F : ℝ} {M : Waves.Four}
    {K : Space Ω → Fourier} {ρ : Law} (hK : Measurable K)
    (hρ : (μ₀).map K = (ρ : Measure Fourier))
    (hw : y.S*(3/2*frequency p) ≤ 1/8)
    (hB : Weighted Q (w.centered Q) (Real.sqrt y.S) B)
    (hd : |(∫ ω, v.diagGap p ω ∂μ₀) - coord M p| ≤ D)
    (hi : ∀ q ∈ ({0,p} : Finset (Grid 4)),
      Integrable (fun ω => |diag j k q (K ω) - v.measureAt 1 q ω|) μ₀)
    (hf : ∀ q ∈ ({0,p} : Finset (Grid 4)),
      (∫ ω, |diag j k q (K ω) - v.measureAt 1 q ω| ∂μ₀) ≤ F) :
    Integrable (diagonalError j k M p) (ρ : Measure Fourier) ∧
    (∫ x, diagonalError j k M p x ∂(ρ : Measure Fourier)) ≤
      2*F+(Real.sqrt (fixedPrice p ^2 * y.S^2 * B)+D) :=
  diagonal_transfer (v.measureAt 1) hK hρ (v.gap_L2 ha w hs hr p)
    (v.fixed_abs ha hG w hs hr p hw hB hd) hi hf

end Reference
end Critical.Shield.Reset
end
