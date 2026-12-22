import PaperAlignment.AnchorBalance
import PaperAlignment.PowerLensSlideBeamPeak

/-! Simultaneous preservation of all five measured quantities at a boundary. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance anchMotionFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 500000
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
open Tangent.Anchored Shot
local notation "Op" => UnitTorusOperator
variable {k : ℕ}
set_option Elab.async false

def anchorMass (hj : j ≤ endIndex) (hk : k ≤ endIndex) (X : TangentV) :=
  Anchored.mass (d.site hj) ν₀ (d.invVariation hj hk X) (rad j)

def anchorKinetic (hj : j ≤ endIndex) (hk : k ≤ endIndex) (X : TangentV) :=
  Anchored.kinetic (d.site hj) ν₀ (d.invVariation hj hk X)

def anchorCov (hj : j ≤ endIndex) (hk : k ≤ endIndex) (X : TangentV) :=
  Anchored.covariance (d.site hj) ν₀ (d.invVariation hj hk X)

variable [HeatRatio]

theorem anchored_integrable (hj : j ≤ endIndex) (X : TangentV)
    (hf : d.beamPeak hj X ≠ ⊤) (p : Anchored.Ends) :
    Integrable (d.beamInput hj hj X p) ν₀ := by
  let a := d.site hj
  have hc : Continuous (fun T : Op => a.inversePoint (((a.base^2:ℝ):ℂ) • T) p) := by
    unfold Contact.inversePoint
    fun_prop
  have hm : MemLp (d.beamInput hj hj X p) 128 ν₀ :=
    ⟨hc.comp_aestronglyMeasurable (d.current_global_meas hj hj X),
      lt_of_le_of_lt (le_iSup (fun x => eLpNorm (d.beamInput hj hj X x) 128 ν₀) p)
        (lt_top_iff_ne_top.mpr hf)⟩
  exact hm.integrable (by norm_num)

theorem anchored_motion (hj : j < endIndex) (X : TangentV)
    (hb : d.RowBudget) (hf : d.beamPeak hj.le X ≠ ⊤) :
    d.anchorMass hj.le hj.le X = d.anchorMass hj.le hj X ∧
    d.anchorKinetic hj.le hj.le X = d.anchorKinetic hj.le hj X ∧
    d.anchorCov hj.le hj.le X = d.anchorCov hj.le hj X ∧
    d.anchoredU hj.le hj.le X = d.anchoredU hj.le hj X ∧
    d.anchoredF hj.le hj.le X = d.anchoredF hj.le hj X := by
  have h₁ := d.anchor_balanced hj.le hj.le X hb
  have h₂ := d.anchor_balanced hj.le hj X hb
  have he := h₁.symbol.symm.trans h₂.symbol
  refine ⟨?_,?_,h₁.cov.symm.trans h₂.cov,
    d.anchoredU_move hj X hb (d.anchored_integrable hj.le X hf),
    (h₁.first _).symm.trans (h₂.first _)⟩
  · rw [anchorMass,anchorMass,Anchored.mass,Anchored.mass,he]
  · rw [anchorKinetic,anchorKinetic,Anchored.kinetic,Anchored.kinetic,he]

end Board
end Gauge
end Critical.Shield.Method.Vary
end
