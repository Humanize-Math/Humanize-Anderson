import PaperAlignment.WaveAverageTrecord

/-! The two quantitative consequences for wave readout at a recorded
section. The heat-window constant is eliminated by specializing to 1/4. -/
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

theorem record_moments (L B : ℝ) (hm : MovingProbes m) (hprof : m.Profiles) :
    ∃ B₂ C₄ : ℝ, 0 ≤ B₂ ∧ 0 ≤ C₄ ∧ ∀ᶠ N in atTop,
    ∀ (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
    (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)
    (ht : Fits q.setup N ⌊p.i.length⌋₊ m.width.B) (hp : Principal p.kinetic)
    (hd : β ≤ 10*q.δ) (u : SectionAt r),
    let y := recordContact W φ m p r h ht hp hd u
    ∀ v : Reference y,
    (∀ n : ℕ, y.S * energyBox n ≤ 1/8 →
      WaveMoments (supply P) (fun k : WaveIndex n => v.offAt (momentum k))
        (v.fixedVariance (Shield.law P))
        (v.fixedVariance (Shield.law P) + Reference.boxBias y n * B₂)
        (C₄*y.S^2*4^4) (Reference.boxBias y n * B₂)) ∧
    (∀ l : Grid 4, y.S*(3/2*frequency l) ≤ 1/8 →
      (∫ ω, |v.diagGap l ω - ∫ x, v.diagGap l x ∂supply P| ∂supply P) ≤
        Real.sqrt (Reference.fixedPrice l ^2 * y.S^2 * B₂)) := by
  obtain ⟨B₂,C₄,h₂,h₄,H⟩ := record_kernel W φ m L B hm hprof
    (by norm_num : (0:ℝ) < 1/4) le_rfl
  refine ⟨B₂,C₄,h₂,h₄,?_⟩
  filter_upwards [H] with N hn
  intro p r h ht hp hd u y v
  let z := recordWidth W φ m p r h ht hp hd u v (by norm_num : (0:ℝ) < 1/4) le_rfl
  obtain ⟨hB,hC⟩ := hn p r h ht hp hd u v
  have hc := matrixCube_of_upper p.symm p.cube
  have hs := recorded_stationary W φ m p r h ht hp hd u v hm
  have hr := recorded_real W φ m p r h ht hp hd u v
  constructor
  · intro n hw
    exact v.fixed_orthwaves (G₁:=p.G) rfl hc z hs hr hw hB hC
  intro l hw
  have he : |(∫ ω, v.diagGap l ω ∂supply P) - ∫ ω, v.diagGap l ω ∂supply P| ≤ 0 := by
    rw [sub_self,abs_zero]
  exact (v.fixed_abs (G₁:=p.G) rfl hc z hs hr l hw hB he).trans_eq (add_zero _)

end Critical.Shield.Reset.Comparison
end
