import PaperAlignment.PowerCrudeFreeUniversal
import Critical.AnnulusFreeRareBind
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance pcFreeCodecFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000
set_option maxRecDepth 3500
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


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}


open scoped ENNReal



local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus



open Even
variable {κ : ℝ}

open Alarm.OffBall
local notation "ind" => level s N θ
variable {χ ρ c u v : ℝ}


open Cubic.Feed (duoScale)
open Shot.Backheat Room FreeSum

set_option Elab.async false

theorem raw_complex_version {Z : Type} {I : MeasurableSpace Z} [MeasurableSpace Z] {μ : Measure Z}
    {f : Z → ℂ} (h : Measurable[rawFill μ I] f) :
    ∃ g : Z → ℂ, Measurable[I] g ∧ f =ᵐ[μ] g := by
  classical
  obtain ⟨e,he,hinj⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated ℂ
  have he' := he.measurableEmbedding hinj
  let R := Function.extend e id (fun _ => (0 : ℂ))
  have hr : Measurable R := he'.measurable_extend measurable_id measurable_const
  have hre (z : ℂ) : R (e z) = z := hinj.extend_apply id (fun _ => (0 : ℂ)) z
  have ha (i : ℕ) : ∃ U, MeasurableSet[I] U ∧
      (fun z => e (f z) i = true) =ᵐ[μ] U := by
    exact ((measurable_pi_apply i).comp (he.comp h)) (measurableSet_singleton true)
  choose U hU hE using ha
  let Y (z : Z) (i : ℕ) := if z ∈ U i then true else false
  have hy : Measurable[I] Y := by
    letI : MeasurableSpace Z := I
    exact measurable_pi_lambda _ fun i => Measurable.ite (hU i) measurable_const measurable_const
  refine ⟨R ∘ Y,hr.comp hy,?_⟩
  filter_upwards [ae_all_iff.mpr hE] with z hz
  have heq : e (f z) = Y z := by
    funext i
    have hu : (e (f z) i = true) = (z ∈ U i) := hz i
    unfold Y
    rw [←hu]
    cases e (f z) i <;> simp
  exact (hre (f z)).symm.trans (congrArg R heq)

/-- Raw white-noise samples in a spatial ball, with no later level retained. -/
def sourceInfo (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (l : ℕ) (u : UnitTorus) (r : ℝ) :=
  MeasurableSpace.comap (fun (z : ℕ → Ω) (i : Fin (l+1) × RawTest (Metric.closedBall u r)) =>
    W.evaluate i.2.val (z i.1)) inferInstance

theorem sourceInfo_le {I : RawInfo Ω} {U : ℕ → Set UnitTorus} {l : ℕ}
    {u : UnitTorus} {r : ℝ} (h : LaneMatch W U I)
    (hu : ∀ i ≤ l, Metric.closedBall u r ⊆ U i) :
    sourceInfo W l u r ≤ rawFill ν₀ I.space := by
  apply Measurable.comap_le
  apply rawPi
  intro i
  apply h.read
  filter_upwards [i.2.property] with y hy ht
  exact hy fun hx => ht (hu _ (Nat.le_of_lt_succ i.1.isLt) hx)

end Board
end Gauge
end Critical.Shield.Method.Vary
end
