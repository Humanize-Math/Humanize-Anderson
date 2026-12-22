import PaperAlignment.EarlierNearRead
import PaperAlignment.EarlierNearCompare

/-! Motion comparison after summing all direction cells. The local gradient is compared only on the inner cells. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 920000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal

variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces


open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {y : ℝ} (e : s.Shot y)



local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "obs" => s.grid.firstFace y
local notation "obsA" => d.point e
local notation "obsR" => Real.exp y


variable {κ G Y m₀ D : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))}
local notation "dir" => Directions (last+1)
local notation "π₀" => coord (last+1)

theorem motion_difference {x : UnitTorus} (hj : j < endIndex) (X : TangentV) (hp : p ≠ 0)
    (hu : obsR ≤ 1) (hk : 0 < κ) (hg : 0 ≤ G) (hc : D ≤ κ*(m₀/2))
    (hμ : μ ≤ twins W (testing R x)) (u : PT)
    (hh : ∀ᵐ z ∂μ, (h₀).LocalJump (last+1) (obs) z.1 (obsA) κ (obsR) G ∧
      (h₀).LocalJump (last+1) (obs) z.2 (obsA) κ (obsR) G)
    (ht : ∀ᵐ z ∂μ, ∀ t : dir,
      ‖Reading.jump (obsA) z.1 ((h₀).jointRate (π₀) (obs) z.1 t) u -
        Reading.jump (obsA) z.2 ((h₀).jointRate (π₀) (obs) z.2 t) u‖ ≤ G * ‖t‖ * Real.exp (-D))
    (b : Seed.Cover (obsR))
    (he : ∀ᵐ z ∂μ, ∀ i, dist (b.center i) u.1 ≤ m₀*obsR/2 →
      crudeCell b i (d.annularVelocity hj X z.1) = crudeCell b i (d.annularVelocity hj X z.2))
    (hb : ∀ i, Bound ν₀ p (fun z => crudeCell b i (d.annularVelocity hj X z)) Y) :
    Capped μ p (fun z => Reading.report (obsA).positive (d.pointMotion e j X z.1) u -
        Reading.report (obsA).positive (d.pointMotion e j X z.2) u)
      ((G*Real.exp (-(D/2))) * (packing (κ/2) * (Y+Y))) := by
  let hU := (OffBall.rawInfo W (testing R x)).le
  have ha := Twin.first ν₀ hU
  have ha' := Twin.second ν₀ hU
  have h := motion_contrast hp hg (Real.exp_pos _) hu hk hc b Prod.fst Prod.snd
    (fun z => d.annularVelocity hj X z.1) (fun z => d.annularVelocity hj X z.2)
    hh ht he (fun i => ((hb i).lift Prod.fst ha).capped.mono_measure hμ)
      (fun i => ((hb i).lift Prod.snd ha').capped.mono_measure hμ)
  refine h.major ?_
  filter_upwards [ae_mono hμ (ha.quasiMeasurePreserving.ae (d.motion_entry e hj X)),
    ae_mono hμ (ha'.quasiMeasurePreserving.ae (d.motion_entry e hj X))] with z h₁ h₂
  rw [h₁ u,h₂ u]

end Board
end Gauge
end Critical.Shield.Method.Vary