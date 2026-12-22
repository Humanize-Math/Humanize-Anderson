import PaperAlignment.AnchorMotion

/-! Recover the derivative under the original probability law from the raw
variation on a scheduled observation. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance anchRawFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 360000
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

theorem invVariation_raw (hj : j ≤ endIndex) (hk : k ≤ endIndex) (X : TangentV) :
    let e := s.scheduled d.fit d.small hj
    d.invVariation hj hk X =
      ((d.site hj).S : ℂ) • d.rawDerivative hk X e.bound e.arc := by
  intro e
  funext z
  let a := d.site hj
  rw [Pi.smul_apply,d.invVariation_eq hj hk X z]
  simp only [rawDerivative]
  change _ = (a.S:ℂ) • ((-a.S⁻¹:ℝ):ℂ) • _
  rw [smul_smul,←Complex.ofReal_mul,mul_neg,mul_inv_cancel₀ a.positive.ne',
    Complex.ofReal_neg,Complex.ofReal_one,neg_smul,one_smul]
  rfl

theorem invVariation_mem {σ : ℝ} (hσ : 0 < σ) (hh : d.ShortPointOrders hσ X 128 H)
    (hj : j ≤ endIndex) (hk : k ≤ endIndex) :
    MemLp (d.invVariation hj hk X) 4 ν₀ := by
  let e := s.scheduled d.fit d.small hj
  have hm := (((hh hk e.bound e.arc).1.2 4 (by norm_num))).1
  rw [ENNReal.ofReal_ofNat] at hm
  rw [d.invVariation_raw hj hk X]
  exact hm.const_smul _

end Board
end Gauge
end Critical.Shield.Method.Vary
end
