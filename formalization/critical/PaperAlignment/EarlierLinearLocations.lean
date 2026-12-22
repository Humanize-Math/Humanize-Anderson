import PaperAlignment.EarlierLinearBound
import PaperAlignment.EarlierNearGeometry

/-! Physical observation balls at interior points and immediately before the next motion. -/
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

variable {E : Set (ℕ → Ω)} {X : TangentV} {H γ K₀ : ℝ}





variable {η Z α : ℝ}


theorem earlier_motion_locations
    (hk : k ≤ endIndex) (hu : 4*(16*|M|+2) ≤ N^(θ/2))
    (h : Regime C N θ) (hr : ∀ j < k, rad j ≤ obsR)
    (hh : d.MotionFull e i k l X H κ η Z K₀) (u : PT)
    (hm : 0 ≤ m₀) :
    let localizes := fun ρ : ℝ =>
      ∃ Y : (ℕ → Ω) → ℂ, Measurable[(OffBall.rawInfo W (Metric.closedBall u.1 ρ)).space] Y ∧
        Bound ((ν₀).restrict ((h₀).safe (obs))) 128 (fun z => d.annularEntry e i k X u z - Y z)
          (d.motionAmount X H κ η Z K₀ m₀ l)
    localizes ((m₀+motionWindow M N θ)*obsR) ∧
    (rad k ≤ obsR → localizes (m₀*obsR)) := by
  intro loc
  have hn := zero_lt_one.trans d.fit.positive
  have hp : 0 ≤ motionWindow M N θ := by unfold motionWindow; positivity
  constructor
  · apply (hh u m₀ hm).2 _ (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hp) (Real.exp_pos _).le)
    intro _ j hj
    exact (d.earlier_window_inside (hr _ (Finset.mem_Ico.mp hj).2) hm).2
  intro hx
  apply (hh u m₀ hm).2 _ le_rfl
  intro h₁ j hj
  have hj' := (Finset.mem_Ico.mp hj).2
  have h₂ : 4 ≤ m₀ := (le_max_left _ _).trans h₁
  exact d.earlier_window_next (hj'.trans_le hk) hu
    ((d.fit.site_le h (Nat.succ_le_of_lt hj') hk).trans hx) (by linarith only [h₂])

end Board
end Gauge
end Critical.Shield.Method.Vary