import Critical.AnnulusPowerUniform
import Critical.SpatialRestartModerateFlags
import Critical.SpatialTotalKernelGauge
import Critical.SpatialRestartFourthUnion

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance powerSixteenReadiedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


namespace Room

open Alarm.OffBall
variable {η C T t : ℝ} {ζ₀ : Spatial.Deep.Depth}




open Spatial.Quartic

theorem ready16 (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (family : Alarm.Family m)
    (hc : Clipping W φ (64*(Spatial.Deep.bump ζ₀).val) B)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hβ : β ≤ 1/100000000) :
    ∀ᶠ l in atTop, ∀ J : ℝ,
      Spatial.Deep.ScarceAt (Spatial.Deep.bump ζ₀) W φ m 2 B J ((rateAt l).height φ β J) ∧
      Spatial.Quartic.ModerateFlags W φ m 2 B J ((rateAt l).height φ β J) := by
  filter_upwards [Spatial.Deep.all_scarce W φ m 2 (by norm_num) family hh hB hc hδ hβ hT,
    uniform_tailed16 W φ m 2 (by norm_num) family hB hT] with l hs hp
  intro J
  obtain ⟨e,he,hz⟩ := hp J
  exact ⟨hs J,Spatial.Quartic.moderate_flags he family.profiles family.moving (by norm_num) hB hz⟩

end Room
end Gauge
end Critical.Shield.Method.Vary
