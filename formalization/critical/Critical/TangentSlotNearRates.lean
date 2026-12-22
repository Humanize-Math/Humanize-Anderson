import Critical.TangentSlotNearMix
import Critical.TangentSlotScheduled
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotNearRatesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance slotNearRatesSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotNearRatesBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Dᵣ" => UnitTorusDomain

local notation "S₀" => s.grid.t (i+1)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "a₀" => 5*(A^4*(t₀)) + (cost₀)




theorem guard_fee {γ κ : ℝ} (hγ : 0 < γ) (hκ : 0 < κ) (c D : ℝ) :
    ∀ᶠ A in atTop, ∀ {r R H Y U : ℝ}, 0 < r → R ≤ D*A*r → 0 < H → H ≤ Y →
      U ≤ Real.exp (c*A)*H →
      4096*(Real.exp A^21)^11*Real.sqrt (Real.exp (-(γ*A^3)))*
        ((H+U)+4*(Real.exp (c*A)*H)) ≤ quietRate κ R r*Y := by
  let L := 1000+|c|+κ/3000*D
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (2*L/γ)]
    with A ha hu r R H Y U hr hR hh hy hU
  have hp := zero_lt_one.trans_le ha
  have he : Real.exp (c*A) ≤ Real.exp (|c| *A) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_abs_self c) hp.le)
  have he' : (H+U)+4*(Real.exp (c*A)*H) ≤ 6*(Real.exp (|c| *A)*H) := by
    linarith only [mul_le_mul_of_nonneg_right he hh.le,hU,le_mul_of_one_le_left hh.le
      (Real.one_le_exp_iff.mpr (mul_nonneg (abs_nonneg c) hp.le))]
  have hg : (4096:ℝ)*6 ≤ Real.exp (700*A) := by
    have hz := Real.add_one_le_exp (350*A)
    rw [show 700*A = 350*A+350*A by ring,Real.exp_add]
    nlinarith only [hz,ha]
  refine (mul_le_mul_of_nonneg_left he' (by positivity :
      0 ≤ 4096*(Real.exp A^21)^11*Real.sqrt (Real.exp (-(γ*A^3))))).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hy (quietRate_pos _ _ _).le)
  refine le_trans (b:=((4096*6)*(Real.exp A^21)^11*Real.sqrt (Real.exp (-(γ*A^3)))*Real.exp (|c| *A))*H)
    (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right ?_ hh.le)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hg (pow_nonneg (show 0 ≤ Real.exp A^21 by positivity) 11)) (Real.sqrt_nonneg (Real.exp (-(γ*A^3)))))
    (Real.exp_pos (|c| *A)).le).trans ?_
  rw [←pow_mul,←Real.exp_nat_mul,Real.sqrt_eq_rpow,←Real.exp_mul,← Real.exp_add,←Real.exp_add,
    ← Real.exp_add,quietRate,Real.exp_le_exp]
  push_cast
  have hL : 2*L ≤ A^2*γ := (div_le_iff₀ hγ).mp
    (hu.trans (le_self_pow₀ ha (by decide : (2:ℕ) ≠ 0)))
  have ht := mul_le_mul_of_nonneg_right hL hp.le
  unfold L at ht
  linarith only [ht,ha,mul_le_mul_of_nonneg_left ((div_le_iff₀ hr).mpr hR)
    (show 0 ≤ κ/3000 by positivity)]

end Board
end Gauge
end Critical.Shield.Method.Vary
