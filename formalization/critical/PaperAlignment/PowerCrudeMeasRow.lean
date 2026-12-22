import PaperAlignment.PowerCrudeMeasJet
import PaperAlignment.CrudeMeasured
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance pcMeasRowFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 640000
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

open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}

open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
open Tangent.Match Even
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {k p : ℕ} {t H c : ℝ} {X : TangentV}


open Shot

theorem running_measured_global (hk : k ≤ endIndex) (X : TangentV) (hj : j ≤ s.grid.k)
    (ht : t ∈ s.grid.arc j) :
    AEStronglyMeasurable (d.runningRow hk X hj ht) ν₀ := by
  let v := forward (r₀) w.2.1.2.1 X
  let a := (h₀).contact hj ht
  have hb : StronglyMeasurable a.b.V := by
    have hh := s.potential_meas j w
    rw [funext ((h₀).potential j)] at hh
    exact hh
  have hg := green_meas a hb
  have hi := insertion_meas a hb v.2.1
  have hm := (d.motion hk X).measured
  obtain ⟨V,hV,he⟩ := (h₀).field_version (coord (s.grid.firstFace (-Critical.Budget.a*A)+1)) hj hm
  have hh : AEStronglyMeasurable (fun z => (d.motion hk X).response j z * a.G z) ν₀ := by
    refine (Room.measured_compact hV hg.aestronglyMeasurable
      (.of_forall (Room.frozen_green_compact a))).congr ?_
    exact he.mono fun z hz => congrArg (· * a.G z) hz
  have hu : AEStronglyMeasurable (fun z => d.U hk X j z * a.G z) ν₀ := by
    simp only [U,value,smul_mul_assoc]
    exact hh.const_smul (Shot.factor A (r₀) w.2.1.2.1 X)
  have ht' := (h₀).tangent_global_meas d.room v hj
  have hf : AEStronglyMeasurable
      (fun z => ((h₀).tangentJet j z v - d.U hk X j z) * a.G z) ν₀ := by
    simp only [sub_mul]
    exact (ht'.mul hg.aestronglyMeasurable).sub hu
  exact (hg.aestronglyMeasurable.mul
    (hi.aestronglyMeasurable.add hf)).const_smul ((-(a.base^2)⁻¹ : ℝ):ℂ)
theorem rowEntry_measured_global (hk : k ≤ endIndex) (X : TangentV) (hj : j ≤ s.grid.k)
    (ht : t ∈ s.grid.arc j) (x : PT) :
    AEStronglyMeasurable (d.rowEntry hk X hj ht x) ν₀ := by
  have hc : Continuous (fun T : Op => Reading.report ((h₀).contact hj ht).positive T x) := by
    unfold Reading.report physicalHeatSmoothedKernel
    fun_prop
  exact hc.comp_aestronglyMeasurable (d.running_measured_global hk X hj ht)

end Board
end Gauge
end Critical.Shield.Method.Vary


end
