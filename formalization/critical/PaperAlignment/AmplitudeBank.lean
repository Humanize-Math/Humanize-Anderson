import PaperAlignment.AmplitudeProbes
import Critical.ScoreHeatSeed

/-! The selected method really includes all signed permutations and
its auxiliary mollifier has the required symmetry. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Method Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance amplitudeBankFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 730000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
open Method.Vary
variable {L T α : ℝ} {rates : Contact.Rates} {e : TailRange}

variable {b : ℝ}



namespace Parameters
variable (p : Parameters α b β) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (B : ℝ)

variable (d : Direct.List) (n : ℕ)

theorem heatCandidate_permuted :
    Critical.Amplitude.SymmetricProbes (p.heatCandidate φ W B d n) := by
  intro w _ r
  exact ⟨Critical.Amplitude.positions r (n+1),fun i y =>
    Critical.Amplitude.permute_tests r (table (p.heatWidth_nonneg φ W B) d n) w i y⟩

theorem heatCandidate_density (hφ : Critical.Amplitude.SymmetricKernel φ) :
    Critical.Amplitude.SymmetricKernel (p.heatCandidate φ W B d n).d.φ :=
  Critical.Amplitude.normalize_symmetric hφ

end Parameters
end Critical.Shield.Alarm.Selection
