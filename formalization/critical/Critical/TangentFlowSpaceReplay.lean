import Critical.TangentFlowSpaceRegionLift
import Critical.TangentFlowSpaceAppend
import Critical.AnnulusRawGrid

/-! A rotation generated on a prefix keeps its Gaussian integration by parts
    identity after the tape receives further independent coordinates. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spaceReplayFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 890000
set_option synthInstance.maxHeartbeats 120000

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
local instance spaceReplaySpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spaceReplayBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Channel
open scoped ScoreNoise



open Tangent.Cylindrical.Local


def extendTape (j l : ℕ) : h.Tape j →L[ℝ] h.Tape l :=
  ContinuousLinearMap.pi fun i => if hi : i.val < j+1 then
    ContinuousLinearMap.proj (R:=ℝ) (φ:=fun i => (h.channels j i).signal) ⟨i.val,hi⟩
  else 0

theorem extendTape_inject (j l : ℕ) (u : Directions (j+1)) :
    h.extendTape j l (Channel.inject (h.channels j) u) = h.combined (coord (j+1)) l u := by
  funext i
  simp only [extendTape,combined,ContinuousLinearMap.pi_apply,ContinuousLinearMap.comp_apply]
  by_cases hi : i.val < j+1
  · rw [dif_pos hi]
    rfl
  · rw [dif_neg hi,coord,dif_neg hi]
    simp

theorem extendTape_joint {l : ℕ} (hj : j ≤ l) (u : Directions (j+1)) :
    Channel.inject (h.channels l) (appendNoise (Nat.succ_le_succ hj) u) =
      h.combined (coord (j+1)) l u := by
  funext i
  simp only [Channel.inject,combined,ContinuousLinearMap.pi_apply,
    ContinuousLinearMap.comp_apply,coord_apply,appendNoise_coord]

namespace RawMotion
variable [StandardBorelSpace Ω] [Nonempty Ω]
  {Γ I : Type} [MeasurableSpace Γ] {h} (b : h.RawMotion j Γ I)

theorem swirls_after (ha : 1 ≤ A) {l : ℕ} (hl : j ≤ l) :
    Nonempty (h.Swirls (coord (j+1)) b.perturb (b.offset : Measure Γ) l) := by
  obtain ⟨r⟩ := b.swirls ha
  choose c hc he using b.measures.regionLift W (b.pairs.stencil j)
    (Nat.succ_le_succ hl) (h.channels l) (h.combined (coord (j+1)) l)
    (h.extendTape_joint hl) (h.extendTape j l) (h.extendTape_inject j l)
  exact ⟨⟨c,.of_forall hc,r.charts.measured,r.charts.square⟩,r.budget,.of_forall he⟩

end RawMotion
end Room
end Gauge
end Critical.Shield.Method.Vary
