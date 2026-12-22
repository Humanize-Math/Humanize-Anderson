import Critical.TangentSlotPulseCoeff
import Critical.TangentSlotPulseNoise
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotNearFeeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 540000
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


local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => Mesh.firstFace (Gauge.grid s) (rtime i))
local notation "history" => Room.records (h₀) (r₀)

open Cubic.Warm


open Tangent.Even
local notation "Op" => UnitTorusOperator

open Shot.Thermal
local notation "H₀" => UnitTorusL2
local notation "Z₀" => (ℕ → Ω)
variable {i l : ℕ} {c : ℝ} {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ]


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
variable {k n r o : ℕ}
open Shot.Backheat Room

local instance slotNearFeeSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotNearFeeBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

open Shot
local notation "PT" => UnitTorus × UnitTorus
local notation "Dᵣ" => UnitTorusDomain
local notation "ℓ₀" => level s N θ k
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => Real.sqrt (s.grid.t (ℓ₀+1))
local notation "window₀" => A^4*(t₀)
local notation "size₀" => A^3*(rad k)




theorem pulse_order {S H A u T L D : ℝ} (ha : 1 ≤ A)
    (hs : 0 < S) (hu : S ≤ 1) (hh : 0 ≤ H) (ho : 0 ≤ u) (o : ℕ)
    (hc : c*A ≤ T) (hc' : K*A ≤ T) :
    D/S^3 * (A^o*H) +
      3*(L/S)*((L/S)*Real.exp (-T)) *
        (2*(Real.exp (c*A)*H) + Real.exp (K*A)*(A^o*H)) +
      (L/S)^2*(2*Real.exp ((u+16)*A)*H*Real.exp (-(2*(u+16)*A))) ≤
        (D+11*L^2)*A^o*H/S^3 := by
  let V := A^o
  have hv : 1 ≤ V := one_le_pow₀ ha
  have hbase (x : ℝ) (hx : x*A ≤ T) : Real.exp (-T)*Real.exp (x*A) ≤ 1 := by
    rw [←Real.exp_add,Real.exp_le_one_iff]
    linarith
  have h₁ : Real.exp (-T)*Real.exp (c*A)*S ≤ V :=
    (mul_le_one₀ (hbase c hc) hs.le hu).trans hv
  have h₂ : Real.exp (-T)*Real.exp (K*A)*S*A^o ≤ V :=
    mul_le_of_le_one_left (by positivity) (mul_le_one₀ (hbase K hc') hs.le hu)
  have h₃ : Real.exp ((u+16)*A)*Real.exp (-(2*(u+16)*A))*S ≤ V := by
    refine (mul_le_one₀ ?_ hs.le hu).trans hv
    rw [← Real.exp_add,Real.exp_le_one_iff]
    linarith only [mul_nonneg (show 0 ≤ u+16 by linarith only [ho]) (zero_le_one.trans ha)]
  rw [le_div_iff₀ (pow_pos hs _)]
  have hw : 0 ≤ L^2*H := by positivity
  calc
    _ = D*V*H+(6*(Real.exp (-T)*Real.exp (c*A)*S) + 3*(Real.exp (-T)*Real.exp (K*A)*S*A^o) +
        2*(Real.exp ((u+16)*A)*Real.exp (-(2*(u+16)*A))*S))*(L^2*H) := by
      unfold V
      field_simp
      ring
    _ ≤ D*V*H + (11*V)*(L^2*H) := add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (by linarith only [h₁,h₂,h₃]) hw)
    _ = _ := by unfold V; ring


end Board
end Gauge
end Critical.Shield.Method.Vary
