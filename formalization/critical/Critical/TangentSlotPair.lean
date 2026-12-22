import Critical.TangentThermalSlotEvents
import Critical.TangentSlotInterior

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotPairFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1400000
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

local instance slotPairSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotPairBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Dᵣ" => UnitTorusDomain

open Alarm.OffBall.Collar

local notation "window₀" => A^4*(t₀)

/-- The coefficient and the retained tangent agree in the inner windows of
a conditionally resampled tape.  The unmarked coefficient agrees as an
operator there.  For the tangent the two ends of the test may be separated. -/
theorem paused_pair (hd : DecisionJets W φ m B) (hs : d.DecisionSignals)
    (hk : k ≤ endIndex) (X : TangentV) (hi : i < s.grid.k) (hw : w ∈ Plate β J A)
    (nh : (k : ℝ) ≤ A) (hB : Real.exp 2 * (8*(2+1+B+1)) ≤ A^2)
    (hφ : 2*φ.radius ≤ A) (hm : m.d.φ.radius ≤ A) (ha : m.dependency ≤ A)
    {f : ℕ} (hf : 60 ≤ f) (ht : A^f*s.grid.t (i+1) ≤ s.grid.t (l+1)) (x : UnitTorus) :
    let T (z : ℕ → Ω) := d.frozenState ((pause_le s N θ k i).trans hk) X z i
    ∀ᵐ z ∂twins W (testing (sensorRadius s l) x),
      (∀ v : H₀, Inside v x (5*(window₀)) →
        s.potentialAt i w z.1 v = s.potentialAt i w z.2 v) ∧
      (z.1 ∈ (h₀).safe i → z.2 ∈ (h₀).safe i →
        ∀ a : UnitTorus, ∀ u v : Dᵣ, Screen.Supported u (testing (window₀) a) →
          Screen.Supported v (testing (window₀) x) →
          ⟪(u:H₀),T z.1 (v:H₀)⟫_ℂ = ⟪(u:H₀),T z.2 (v:H₀)⟫_ℂ) := by
  intro T
  have hh := (pause_le s N θ k i).trans hk
  let V := (d.motion hh X).perturb
  let p := passing w A (r₀) X
  obtain ⟨hr,hp,hu⟩ := d.slot_interior hw hi hB hφ hm ha hf ht
  have he := (h₀).twin_match hi x hr (show _ ≤ sensorRadius s l by linarith only [hu,hp])
  filter_upwards [he,(h₀).twin_jet d.room p hi x hr hu,
    (h₀).match_rate (π₀) hi.le (testing (sensorRadius s l) x),
    d.paused_silent hk X hi hw nh hφ hm ha hf ht x] with z hz hj hv ht'
  refine ⟨fun v hv => (h₀).match_potential hz hv,?_⟩
  intro h₁ h₂ a u v h₃ h₄
  have h₅ : Inside (v:H₀) x (5*(window₀)) :=
    (show Inside (v:H₀) x (window₀) from h₄).mono
      (le_mul_of_one_le_left (by positivity) (by norm_num))
  have hg : (h₀).frozenGood i z.1 := (h₀).frozenSafe_good ((hs.safe hi.le).symm ▸ h₁)
  have heq := ht' hg a u v h₃ h₄
  rw [(hd (h₀) hi.le).2.2,map_sub,ContinuousLinearMap.sub_apply,inner_sub_right] at heq
  have hT (y : ℕ → Ω) : T y = (h₀).jet p s.surface i y +
      (h₀).jointRate (π₀) i y (V.average volume y) := hs.state hi.le hh X y
  rw [hT,hT,ContinuousLinearMap.add_apply,ContinuousLinearMap.add_apply,inner_add_right,
    inner_add_right,hj h₁ h₂ _ h₅,sub_eq_zero.mp heq,hv hz _ _ h₅]

end Board
end Gauge
end Critical.Shield.Method.Vary
