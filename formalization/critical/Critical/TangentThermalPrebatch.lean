import Critical.TangentThermalPreentry
import Critical.TransitMomentQuarter
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentThermalPrebatchFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000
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


omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem priced_difference {S : Set (ℕ → Ω)} (hS : MeasurableSet S)
    {u v f : (ℕ → Ω) → ℂ} {Y Z : ℝ}
    (hu : Capped ((ν₀).restrict S) 128 u Y)
    (hv : Capped ((ν₀).restrict S) 16 v Z) (hf : ∀ z ∈ S, f z = u z - v z) :
    Capped ((ν₀).restrict S) 16 f (Y+Z) := by
  have hh : Capped ((ν₀).restrict S) 16 (S.indicator u) Y :=
    (release_early hu hS (by decide : 16 ≤ 128)).mono_measure Measure.restrict_le_self
  refine (hh.sub hv (by decide)).major ?_
  filter_upwards [ae_restrict_mem hS] with z hz
  rw [Set.indicator_of_mem hz, hf z hz]

variable {r n : ℕ} {t : ℝ}
def outage (n r : ℕ) : Set (ℕ → Ω) :=
  (h₀).cloud (indices endIndex) n (historyWidth (2*n*r))

def Sound (n r : ℕ) : Prop :=
  MeasurableSet (d.outage n r) ∧ (ν₀).real (d.outage n r) ≤ Real.exp (-(cloudRate m)*A)

def panelEvent (hj : j+1 < endIndex) (n r l : ℕ) (t : ℝ) (p : Ends) (k : Fin (2*n*r+1)) :
    Set (ℕ → Ω) :=
  let Y := (h₀).safe l \ d.outage n r
  if j < 2*n*r then Y else
    Y ∩ {z | d.absent (i:=j-k.val) (by omega) l t p z}

def LateEntry (X : TangentV) (hj : j+1 < endIndex) (n r : ℕ) (H : ℝ)
    (hl : l ≤ s.grid.k) (ht : t ∈ s.grid.arc l) (p : Ends) : Prop :=
  let Y := (h₀).safe l \ d.outage n r
  let a := (h₀).contact hl ht
  let V := d.supplied X (lagged hj) l
  let D := Real.exp (A/4000)*H/(radiusTime t)^3
  (j < 2*n*r → Capped ((ν₀).restrict Y) 16 (Shot.changeJet a 0 V p) D) ∧
  (2*n*r ≤ j → ∀ i, ∀ hi : i ≤ j, j ≤ i+2*n*r →
    let hi' : i ≤ endIndex := hi.trans (by omega)
    Capped ((ν₀).restrict (Y ∩ {z | d.absent hi' l t p z})) 16
      (Shot.changeJet a (d.force hi' hi' X) V p) D)

def LateStrip (X : TangentV) (hj : j+1 < endIndex) (n r : ℕ) (H : ℝ) : Prop :=
  ∀ l, ∀ hl : l ∈ Set.Icc (indices (j+1)) (indices (j+2)), ∀ b, ∀ hx : b ∈ s.grid.arc l,
      b ∈ Set.Icc (rtime (j+1)) (rtime (j+2)) →
      let h₁ := hl.2.trans (s.scheduled d.fit d.small hj).bound
      ∀ p : Ends, d.LateEntry X hj n r H h₁ hx p

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem panel_meas (hj : j+1 < endIndex) (he : d.Sound n r) (hl : l ≤ s.grid.k)
    (t : ℝ) (p : Ends) (k : Fin (2*n*r+1)) : MeasurableSet (d.panelEvent hj n r l t p k) := by
  have hh := ((h₀).safe_meas hl).diff he.1
  unfold panelEvent
  dsimp only
  split_ifs
  · exact hh
  · exact hh.inter (d.absent_meas _ _ _ _)

end Board
end Gauge
end Critical.Shield.Method.Vary
