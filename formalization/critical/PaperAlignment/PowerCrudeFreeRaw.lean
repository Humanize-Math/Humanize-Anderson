import PaperAlignment.PowerCrudeMeasRow
import PaperAlignment.PowerCrudeFreeHeat
import Critical.AnnulusFreeRareApplied
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance pcFreeRawFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Shot Even.Pieces
local notation "rad" => Tangent.Radii.radius N A θ

open scoped ENNReal
open FreeSum
local notation "load₀" => d.physicalReadings
variable {g : ℝ}


theorem current_global_meas (hj : j ≤ endIndex) (hk : k ≤ endIndex) (X : TangentV) :
    AEStronglyMeasurable (d.current hj hk X) ν₀ := by
  let p := s.scheduled d.fit d.small hj
  have he : d.current hj hk X = d.runningRow hk X p.bound p.arc :=
    funext fun z => (d.runningRow_block hk X p z).symm
  rw [he]
  exact d.running_measured_global hk X p.bound p.arc

theorem moved_global_meas (hj : j < endIndex) (X : TangentV) (x : PT) :
    AEStronglyMeasurable (d.moved hj X x) ν₀ := by
  let a := d.site (j:=j+1) hj
  let b := d.site hj.le
  let P₀ := Reading.projected (d.seedEntry hj.le X)
  let f (T : Op) := Reading.report a.positive (Reading.carry a b (T - P₀)) x
  have hf : Continuous f := by
    unfold f Reading.carry Reading.report physicalHeatSmoothedKernel
    fun_prop
  exact hf.comp_aestronglyMeasurable (d.current_global_meas hj.le hj X)

theorem remaining_global (hj : j < endIndex)
    (hh : d.Higher X 256 H c)
    (hz : kineticCost s*‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp (c*A)*H) :
    Capped ν₀ 256 (d.remainingKernel hj X)
      ((4/β^2 / (d.site hj.le).S)*(3*(Real.exp (c*A)*H)) +
       (4/β^2 / (d.site hj.le).S)*(3*(Real.exp (c*A)*H))) := by
  let Y := Real.exp (c*A)*H
  let a := d.site hj.le
  let D := 4/β^2 / a.S
  let p := s.scheduled d.fit d.small hj.le
  let Z := fun z => p.forwardMap (h₀) (r₀) z X
  let F := d.current hj.le hj X
  let G := (h₀).safe (level s N θ j)
  have hy : 0 ≤ Y := (norm_nonneg _).trans hh.1
  have ha := a.positive
  have hd : 0 ≤ D := by unfold D; positivity
  have hw := hh.2.1 _ p.bound
  have hF : Capped ν₀ 256 F (D*(3*Y)) :=
    (d.current_256 hj.le hj X hw (hh.2.2 hj _ p.bound)).mono
      (mul_le_mul_of_nonneg_left (by change _ + (Y+Y) ≤ _; unfold Y; linarith only [hz]) hd)
  have hZ : Capped ν₀ 256 Z (D*(3*Y)) := by
    refine (d.forward_256 hj.le X hw).mono (mul_le_mul_of_nonneg_left ?_ hd)
    change _ + Y ≤ _
    unfold Y at hy ⊢
    linarith only [hy,hz]
  have hg : MeasurableSet G := (h₀).safe_meas p.bound
  have hm : AEStronglyMeasurable (G.indicator Z) ν₀ :=
    (aestronglyMeasurable_indicator_iff hg).mpr
      (p.finite_forward (h₀) d.room (r₀) X).aestronglyMeasurable
  have hZi : Bound ν₀ 256 (G.indicator Z) (D*(3*Y)) := by
    have hw' : Capped ν₀ 256 (G.indicator Z) (D*(3*Y)) := by
      refine hZ.major (.of_forall fun z => ?_)
      change ‖G.indicator Z z‖ ≤ ‖Z z‖
      by_cases hz' : z ∈ G
      · rw [Set.indicator_of_mem hz']
      rw [Set.indicator_of_not_mem hz',norm_zero]
      exact norm_nonneg _
    exact hw'.bound hm
  have hs : ‖d.seedEntry hj.le X‖ ≤ D*(3*Y) := by
    have hu := hZi.mean (by decide)
    rw [integral_indicator hg] at hu
    exact hu
  have hc : Bound ν₀ 256 (fun _ => Reading.projected (d.seedEntry hj.le X)) (D*(3*Y)) :=
    Bound.constant (Reading.projected_norm _ (by positivity)
      (fun i => (Reading.raw_bound _ i).trans hs))
  exact hF.sub hc.capped (by decide)

end Board
end Gauge
end Critical.Shield.Method.Vary
end
