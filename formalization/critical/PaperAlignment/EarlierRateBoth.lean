import PaperAlignment.EarlierSample
import PaperAlignment.EarlierRateCost

/-! Finitely many active levels in each of the initial and restarted comparisons. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierRateBothInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 3700000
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

open Alarm.OffBall Alarm.Selection Shot


variable {K₀ : ℝ}





variable {x : UnitTorus} {z z' : ℕ → Ω} {H I : Finset ℕ}
local notation "r₁" => Real.sqrt (s.grid.t (j+1))




variable {F c ξ U₀ : ℝ} {d}

theorem earlier_charge_initial {e : s.Shot y} {E : Set (ℕ → Ω)} {Y : (ℕ → Ω) → ℝ}
    (h : d.RateGates e x z z' U₀ K F G L c ξ)
    (hU : 4*Real.exp y ≤ U₀)
    (hb : d.BareObservation e E n Y) (hz : z ∉ E) (hz' : z' ∉ E) :
    ∃ H : Finset ℕ, H.card ≤ 2*n ∧ H ⊆ Finset.Ico 0 (s.grid.firstFace y) ∧
      ∀ R ≤ U₀, R ≤ A^3*Real.exp y → ∀ v : Input,
        d.firstCharge x R y z z' v ≤
          d.chargeRows x R z z' H v (fun j => (h₀).jet v s.surface j z)
            (fun j => (h₀).jet v s.surface j z') G L c ξ := by
  obtain ⟨H,hH,_,hh⟩ := d.local_initial e hb hz hz' x
  let I := Finset.Ico 0 (s.grid.firstFace y)
  refine ⟨I ∩ H, (Finset.card_le_card Finset.inter_subset_right).trans hH,
    Finset.inter_subset_left,?_⟩
  intro R hR hr v
  unfold firstCharge
  rw [hh v R hr]
  exact earlier_charge_rows h hU hR
    (fun _ hj => (Finset.mem_Ico.mp (Finset.mem_inter.mp hj).1).2) v
    (fun j => (h₀).jet v s.surface j z) (fun j => (h₀).jet v s.surface j z')

theorem earlier_charge_changes {e : s.Shot y} {hi : i ≤ endIndex} {X : TangentV}
    (h : d.RateGates e x z z' U₀ K F G L c ξ)
    (hU : 4*Real.exp y ≤ U₀)
    (hz : d.ChangeCells i hi X y n x z) (hz' : d.ChangeCells i hi X y n x z') :
    ∃ H : Finset ℕ, H.card ≤ 2*n ∧ H ⊆ Finset.Ico (ind i) (s.grid.firstFace y) ∧
      ∀ R ≤ U₀, R ≤ A^3*Real.exp y →
        d.changeCharge hi X x R y z z' ≤
          d.chargeRows x R z z' H (passing w A (r₀) X)
            (d.state hi X z) (d.state hi X z') G L c ξ := by
  obtain ⟨H,hH,_,hh⟩ := d.local_changes e hz hz'
  let I := Finset.Ico (ind i) (s.grid.firstFace y)
  refine ⟨I ∩ H, (Finset.card_le_card Finset.inter_subset_right).trans hH,
    Finset.inter_subset_left,?_⟩
  intro R hR hr
  unfold changeCharge
  rw [hh R hr]
  exact earlier_charge_rows h hU hR
    (fun _ hj => (Finset.mem_Ico.mp (Finset.mem_inter.mp hj).1).2) (passing w A (r₀) X)
    (d.state hi X z) (d.state hi X z')

end Board
end Gauge
end Critical.Shield.Method.Vary