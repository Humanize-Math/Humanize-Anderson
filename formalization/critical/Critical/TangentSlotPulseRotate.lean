import Critical.TangentSlotChanges
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotPulseRotateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance slotPulseRotateSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotPulseRotateBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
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



theorem pulse_shift (hi : i ≤ endIndex) (hk : k ≤ endIndex) (X : TangentV) (l : ℕ)
    (a : Contact (ℕ → Ω) β) (p : PT) :
    pulseChange a (d.force hi hi X) (d.supplied X hk l) p =
      fun z => pulseChange a (d.force hi hi X) (d.supplied X hi l) p z +
      pulseChange a 0 (d.changeResponse X hi hk l) p z := by
  funext z
  have he : d.supplied X hk l z - d.force hi hi X z =
      d.supplied X hi l z - d.force hi hi X z + d.changeResponse X hi hk l z := by
    unfold changeResponse
    rw [←d.updated_direction]
    abel
  simp only [pulseChange,he,ContinuousLinearMap.add_apply,inner_add_right,
    Pi.zero_apply,sub_zero]

/-- Exchanges of the initial strip with an earlier one only involve
the noise directions added between the two stopping indices. -/
def PulseShifts (hj : j < endIndex) (X : TangentV) (l f n o : ℕ) (H χ : ℝ)
    (E : Set (ℕ → Ω)) :=
  o < j → ∀ i, i < l → ∀ hi : i < s.grid.k, A^f*s.grid.t (i+1) ≤ s.grid.t (l+1) →
    s.grid.t (l+1) ≤ A^(f+2+2*(4*n))*s.grid.t (i+1) →
    ∀ k, ∀ hk : k ≤ j, StopBand (s:=s) (N:=N) (θ:=θ) j o i k →
    ∀ p : PT,
    let a := (h₀).contact hi.le (s.grid.arc_right i)
    let hπ := (pause_le s N θ (j+1) i).trans hj
    let V := d.changeResponse X (hk.trans hj.le) hπ i
    Capped ((ν₀).restrict (d.slotSafe (j+1) E)) 128 (pulseChange a 0 V p)
      (strip χ A * H / 2 / (s.grid.t (i+1))^3)

def RotatedSlices (hj : j < endIndex) (X : TangentV) (r f n b : ℕ) (u H χ : ℝ)
    (E : Set (ℕ → Ω)) :=
  forward (r₀) w.2.1.2.1 X ≠ 0 →
    ∀ l ∈ between s N θ j, A^(f+2+2*(4*n))*s.grid.t 0 < s.grid.t (l+1) →
    let a₁ := A^(r+13)*H/scaling w A (r₀) X
    d.OldWindows j l (j-r) u a₁ X ∧
    d.PulseShifts hj X l f n (r+2*n*b+2) H χ E

end Board
end Gauge
end Critical.Shield.Method.Vary
