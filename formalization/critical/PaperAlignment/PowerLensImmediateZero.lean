import PaperAlignment.PowerLensImmediateSensor
import PaperAlignment.PowerLensMildAnnular

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulImmediateZeroulMildReadFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000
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

set_option Elab.async false
variable {σ : ℝ} (hσ : 0 < σ)

variable {i l k : ℕ}


variable [HeatRatio]
open Shot Tangent.FreeSum Alarm.OffBall
variable {r D v g : ℕ} {a₁ H κ G N₁ Q : ℝ} {X : TangentV} {E S : Set (ℕ → Ω)}
local notation "σ₀" => scaling w A (r₀) X


theorem immediate_zero_cost (hreg : Regime C N θ) (hn : 2 ≤ N)
    (hj : j < endIndex) (hjk : j ≤ k) (hk : k ≤ j+1) (hy : rad j ≤ Real.exp y)
    (X : TangentV) (p : PT)
    (hz : ∀ {i}, i ≤ k → Capped ν₀ 256 (d.shortAnnularEntry hσ e i k X p) 0) :
    Bound ν₀ 128 (d.RecentVelocity hσ e k X p) 0 := by
  obtain ⟨i,hi,hend⟩ : ∃ i, i ≤ k ∧ motionEnd N A θ y k = Finset.Ico i k := by
    rcases immediate_index d.fit hreg hn hk hj.le (hk.trans hj) hy with
      ⟨i,hi,_,hend⟩ | he'
    · exact ⟨i,hi,hend⟩
    exact ⟨k,le_rfl,by simp [he']⟩
  have hf : d.RecentVelocity hσ e k X p = d.shortAnnularEntry hσ e i k X p := by
    funext z
    unfold RecentVelocity
    rw [hend]
    rfl
  have hc : Capped ν₀ 256 (d.RecentVelocity hσ e k X p) 0 := by rw [hf]; exact hz hi
  exact (hc.bound (d.immediate_measured e hσ hreg hn hj hjk hk hy X p)).limit (by decide)


end Board
end Gauge
end Critical.Shield.Method.Vary
end
