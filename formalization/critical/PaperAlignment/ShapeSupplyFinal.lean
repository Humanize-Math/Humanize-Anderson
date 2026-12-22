import PaperAlignment.ShapeSupplyAverages
import PaperAlignment.ShapeSupplyParameters
import PaperAlignment.ShapeChordMesh

/-! A common asymptotic threshold for every gauge along the whole
closed segment. The only required basis is for the common support radius. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeSupplyFinal : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 560000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {β N B : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
open MeanPath
namespace ShapeGauges

theorem supplied (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) :
    ∀ᶠ B in atTop, ∀ {β : ℝ} {q : Plan β} (m : Method q.setup),
      m.ReadyBasis (segment φ ψ 0 ⟨le_rfl,zero_le_one⟩) (2+1) B →
      ∀ᶠ L in atTop, ∀ {t : ℝ} (hh : t ∈ Icc (0:ℝ) 1),
      ∀ s : Gauge W (segment φ ψ t hh) m B L, s.Supplied := by
  filter_upwards [segment_averages W φ ψ,eventually_ge_atTop (1:ℝ)] with B he hB β q m hb
  have hl : (0:ℝ) ≤ 2+1 := by norm_num
  filter_upwards [he m hl hb,parameters W m B,
    micro_cost hl (zero_lt_one.trans_le hB) q.setup.bound] with L h₁ h₂ h₃ t hh s
  refine ⟨?_,fun x => h₂ s x,?_⟩
  · intro x
    exact ⟨s.start x,h₃ _ (s.start x).high⟩
  intro x p hp
  have hc : Record.Corridor p.i.length p.i := p.size.length.symm ▸ p.size
  exact h₁ hh p.i (s.start x).low (s.start x).high hc p.c
    (matrixCube_of_upper p.symm p.cube) (point_mass p.size.length p.mass) hp

end ShapeGauges
end Critical.Shield.Method.Vary
end
