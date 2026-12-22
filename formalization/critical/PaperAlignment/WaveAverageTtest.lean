import PaperAlignment.WaveAverageTpriced
import PaperAlignment.WaveAverageTscaled

/-! A physical finite-cutoff wave test. The mode moments, matrix
symmetry, and the ten diagonal expectations are computed on the record. -/
noncomputable section
namespace Critical.Shield.Reset.Comparison
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open RealAxis RealAxis.HeatSymbol Trajectory.FirstContact
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N K B L : ℝ} {q : Plan β} (m : Method q.setup)

open Stay.Source.EndpointKernel Cluster MatrixSmoothing
variable [StandardBorelSpace Ω] [Nonempty Ω]


open Waves Waves.Kernel


theorem record_priced_test (L B : ℝ) (hm : MovingProbes m) (hprof : m.Profiles)
    (s : Waves.Bounds) (A : ℝ) (hV : cost (A+1) 1 1 1 ≤ s.V)
    (hR : 2592*(directions.card:ℝ)*3 ≤ s.R) :
    ∀ᶠ k in atTop,
    ∀ (p : Record.Point (scale k) L) (r : Mesh q.setup (scale k) (micro (L+1) B p.i))
    (h : Start φ (Seed.copy W 0) q.setup (L+1) B (scale k) p.i)
    (ht : Fits q.setup (scale k) ⌊p.i.length⌋₊ m.width.B) (hp : Principal p.kinetic)
    (hd : β ≤ 10*q.δ) (u : SectionAt r), u.s = (2*β)*scale k →
    let y := recordContact W φ m p r h ht hp hd u
    ∀ (v : Reference y) {j : ℕ} {K : Space Ω → Fourier} {ρ μ : Law} {t : ℝ},
    Measurable K → (supply P).map K = (ρ : Measure Fourier) →
    (∀ l : Grid 4, y.S*(3/2*frequency l) ≤ 1/8 →
      Absolute.err (supply P) (offDiag j k l ∘ K) (v.offAt l) ≤ 1/scale k^5 ∧
      Absolute.err (supply P) (diag j k l ∘ K) (v.measureAt 1 l) ≤ 1/scale k^2) →
    1/(s.B*scale k) ≤ v.fixedVariance (Shield.law P) →
    v.fixedVariance (Shield.law P) ≤ A/scale k →
    Modes.matrixCube (v.fixedTensor (Shield.law P)) (1/32) →
    |Waves.clock (2*Real.pi^2*Real.sqrt (v.fixedTensor (Shield.law P)).det/v.fixedVariance (Shield.law P))-
      2*Single.beta j*scale k-t| ≤ s.R*s.slow k →
    lossPrice j k * Paper.BL.ld μ ρ ≤ 1/scale k → s.Test j k t μ := by
  filter_upwards [record_scaled W φ m L B hm hprof,
    scale_tendsto.eventually (eventually_ge_atTop s.B),
    scale_tendsto.eventually (eventually_ge_atTop A)] with k H hN hA
  intro p r h ht hp hd u hu y v j K ρ μ t hK hρ hread hlo hup hG hclock hld
  obtain ⟨hmom,hw,hdiag⟩ := H p r h ht hp hd u hu v
  exact v.fixed_priced_test (Shield.law P) hV hR hN hA hK hρ (hmom A hup) hw hdiag
    hread hlo hup hG hclock hld

end Critical.Shield.Reset.Comparison
end
