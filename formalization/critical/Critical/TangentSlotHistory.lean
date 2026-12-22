import Critical.TangentSlotRequest
import Critical.TangentSlotMeasure
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotHistoryFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance slotHistorySpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotHistoryBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

def ActiveViews (p : Tangent.Budget) (ε : ℝ) (x X : TangentV) (b : ℕ) : Prop :=
  ∀ j, ∀ hj : j < endIndex, ∀ k ∈ between s N θ j,
    ∀ i, ∀ hi : i ≤ j+1, j ≤ i+b →
      Guard (d.frozenPointLaw (j+1)) ((h₀).frozen_touch k)
        (d.frozenSensor (hi.trans hj) X k)
        (Real.exp (A/32000)*d.request p ε x X j)

theorem history_from_views (h : d.DecisionSignals) (hs : d.SafeCost)
    (hp : RateProbes s K) (hm : sensorCost q K ≤ Real.exp A)
    (ha : s.Account (Real.exp (2*A)))
    (hr : Regime C N θ) (hg : 0 < w.2.1.2.1) (hq : w.2.1.2.1^2*N ≤ 64)
    (x X : TangentV) (hj : j+1 < endIndex)
    (hcover : Real.exp (A/32000)*A^(2*n*r+1)+1 ≤ Real.exp (A/8000)) :
    let z := hr.geometry d.fit hg hq
    let p := z.budget hr.ready
    let H := d.request p z.size x X (j+1)
    d.Scalable X H (historyExponent m+60) →
    d.ActiveViews p z.size x X (2*n*r+1) → d.PastView n r X hj H := by
  intro z p H hy hv l hl b _ _ y i hi hgap hi' E k hk
  have hH : 0 ≤ H := by
    refine d.request_pos p ?_ x X hj.le
    have hh := zero_lt_one.trans_le hr.ready.large
    change 0 ≤ w.2.1.2.1*N^(-1/50:ℝ)
    positivity
  obtain ⟨hl₁,hl₂⟩ := Finset.mem_Ico.mp hk
  obtain ⟨a,hai,haj,ha'⟩ := slot_interval (i:=i) (j:=j+1) (N:=N) (θ:=θ) s hl₁
    (hl₂.trans_le hl.2) (by omega)
  have he : a < endIndex := haj.trans_lt hj
  have hh := hv a he k ha' i (show i ≤ a+1 by omega) (by omega)
  have hw : E ⊆ (h₀).safe k := fun z hz => Shot.later_safe (h₀) hl₂.le hz.1.1
  refine d.gate_from_guard h hi' X (d.between_lt he ha') he hs hp hm ha hH hy hh hw ?_ _ _
  have hx := d.slot_request hr hg hq x X hj.le (r:=2*n*r+1) (by omega : j+1-(2*n*r+1) ≤ a) haj
  refine le_trans (add_le_add_right (mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le) H) ?_
  simpa only [add_mul,one_mul,mul_assoc] using mul_le_mul_of_nonneg_right hcover hH

end Board
end Gauge
end Critical.Shield.Method.Vary

