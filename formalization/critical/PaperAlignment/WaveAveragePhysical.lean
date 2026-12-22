import PaperAlignment.WaveAverageRepresent
import PaperAlignment.WaveAverageInverse

/-! From the two physical kernel bounds to the exact cutoff variables.
The source is screened at its own symbol. Its measurement width is
at the recorded kinetic matrix and the squared radius is y.S. -/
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
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local notation "νₑ" => endpointVolume
local notation "ρ₂" => (endpointVolume.prod endpointVolume)
variable {Ω : Type*} [MeasurableSpace Ω] {δ : ℝ} {Q : ProbabilityMeasure Ω}
  {n : ℕ} (y : Contact Ω δ)
local notation "μ₀" => (Q : Measure Ω)

open Seed

def bStar (Q : ProbabilityMeasure Ω) :=
  ∫ ω, centeredU y Q 0 ω ^ 2 ∂(Q : Measure Ω)

def heatCost (t : ℝ) (n : ℕ) := loss n (Real.sqrt y.S) (8*t*energyBox n)

theorem heatCost_le {t : ℝ} (ht : t ≤ y.S) (n : ℕ) :
    heatCost y t n ≤ 320 * Real.pi^2 * (n:ℝ)^2 * y.S := by
  rw [heatCost,loss,Real.sq_sqrt y.positive.le,energyBox]
  linarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg (2*Real.pi*(n:ℝ)))]

namespace Width
variable {y} (w : Width y) {B C : ℝ}

theorem orthwaves (hs : Covariant Q y.unsmoothed) (hr : ∀ ω, PreservesReal (y.field ω))
    (hw : w.t * energyBox n ≤ 1/2)
    (hB : PairCost Q (w.centered Q) (Real.sqrt y.S) B)
    (hC : connectedPrice Q (w.centered Q) ≤ C) :
    WaveMoments μ₀ (Z y (n:=n)) (bStar y Q) (bStar y Q + heatCost y w.t n * B)
      (C * 4^4) (heatCost y w.t n * B) :=
  (w.field hs).waveMoments hB hC (fun k => w.wave_read hr hs k (w.undo_wave hw k).1)
    (w.zero_read hr Q) (fun k => (w.undo_wave hw k).1) (fun k => (w.undo_wave hw k).2)

theorem scaled {A D E : ℝ} (hs : Covariant Q y.unsmoothed)
    (hr : ∀ ω, PreservesReal (y.field ω)) (hw : w.t * energyBox n ≤ 1/2)
    (hB : PairCost Q (w.centered Q) (Real.sqrt y.S) B)
    (hC : connectedPrice Q (w.centered Q) ≤ C)
    (hA : bStar y Q + heatCost y w.t n * B ≤ A/(n:ℝ))
    (hE : C * 4^4 ≤ E/(n:ℝ)^6) (hD : heatCost y w.t n * B ≤ D/(n:ℝ)^3) :
    ScaledMoments μ₀ (Z y (n:=n)) (bStar y Q) A E D :=
  moments_scaled (w.orthwaves hs hr hw hB hC) hA hE hD
end Width

end Kernel
end Critical.Waves
end
