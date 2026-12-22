import Critical.TangentSlotDrive

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularTwinRawRegionFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 830000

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


open Tangent.Cylindrical

namespace Room

variable (h : s.Room w)
open Even.Pieces Alarm.OffBall.Collar
variable [StandardBorelSpace Ω]
local notation "slotTape" => m.restoredTape W φ h.data.i s.grid j

open Alarm.OffBall

/-- Agreement of the restrictions themselves. No extension through
a cutoff is needed, hence only one radius and the padding are charged. -/
theorem twin_region (hj : j < s.grid.k) (x : UnitTorus) {r R : ℝ}
    (hu : r + m.padding φ h.data.i s.grid j ≤ R) :
    ∀ᵐ p ∂twins W (testing R x), matchOn j (slotTape p.1) (slotTape p.2) x r := by
  let E := testing r x
  have he : IsCompact E := Metric.isClosed_closedBall.isCompact
  letI := isCompact_iff_compactSpace.mp he
  have hh (v) (hv : v ∈ E) : Metric.closedBall v (m.padding φ h.data.i s.grid j) ⊆
      testing R x := by
    intro u hu'
    have h₁ := Metric.mem_closedBall.mp hv
    have h₂ := Metric.mem_closedBall.mp hu'
    exact Metric.mem_closedBall.mpr (by linarith only [h₁,h₂,hu,dist_triangle u v x])
  obtain ⟨p,hp,heq⟩ := raw_part W φ h.data.i m s.grid hj he hh
  let V := testing R x
  have hm : Measurable[(rawInfo W V).space] (rawRead W V) := Measurable.of_comap_le le_rfl
  let hU := (rawInfo W V).le
  filter_upwards [(Twin.first ν₀ hU).quasiMeasurePreserving.ae heq,
    (Twin.second ν₀ hU).quasiMeasurePreserving.ae heq,
    Twin.same ν₀ hU (hp.comp hm)] with z ha hb hsame
  have hv := ha.symm.trans (hsame.trans hb)
  intro k a ha'
  exact congrArg (fun f : RegionalNoiseSample E => f ⟨a,ha'⟩) (congrFun hv k)

end Room
end Gauge
end Critical.Shield.Method.Vary
