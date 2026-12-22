import Critical.AnnulusFreeTrackRows

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularCycleVerifiedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 760000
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


open scoped ENNReal



local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus


variable {k : ℕ}


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)




open Even.Pieces
local notation "D₀" => Directions (endLevel+1)
local notation "ord" => Tangent.Radii.order N A θ j
local notation "lag" => lattice N A θ (j+1)
local notation "L₁" => annulus N θ
local notation "C₁" => FreeSum.Cell (ord)

local instance annularCycleVerifiedSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annularCycleVerifiedBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical
open FreeSum
variable {x : UnitTorus} (π : Coupling W (shiftNoise x))


local notation "c₁" => 256*(1+|M|)

/-- A direct verification of the full rows or spatially supported estimates
for the two local probes and the unconditioned gradients. -/
structure CheckedArcs (X : TangentV) (j : ℕ) (g H : ℝ) : Prop where
  rows : d.ProjectedRows X j g H ∨ d.Preserved ∧ d.TrackRows X j g H
  clip : d.AdmissibleClips X j H
  rare : d.RelayRare X j (N^(-1/100:ℝ)*H)
  drift : d.GreenObserved X j H

variable {d}
theorem LocalArcs.checked (h : d.LocalArcs X j g H) : d.CheckedArcs X j g H :=
  ⟨Or.inl h.rows,h.clip,h.rare,h.drift⟩

theorem CheckedArcs.localArcs (h : d.CheckedArcs X j g H)
    (hreg : Regime C N θ) (hmv : MovingProbes m)
    (hr : d.Retention) (hs : d.SafeCost) (hn : 64 ≤ N) (hh : 0 ≤ H)
    (hv : ‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H)
    (hq : Shortage N θ M) (hw : normalPrice ≤ allowance N θ)
    (hg : 0 < g) (ha : 1 ≤ g*A) (hu : θ ≤ 1) (hD : (load₀).D j X ≤ H)
    (hf : d.RowBudget) (h₁ : Reading.report_bound.choose ≤ N) (hl : 100 ≤ Real.log N)
    (hM : 1 ≤ M) (ht : g ≤ 1) (hθ : θ ≤ 1/100000000)
    (hp₀ : SamplingBudget β N θ (c₁))
    (hθ₀ : 0 < θ) (hk : FreeSum.colours (FreeSum.depth N (c₁))^2 ≤ allowance N θ)
    (hd₀ : ∀ hj : j < endIndex, g/4 ≤ |d.rowDen hj|) (hσ : normal256 ≤ N) (hτ : Turn.stop ≤ N)
    (hhi : d.Higher X 256 H (historyExponent m+52))
    (hrare : (ν₀).real d.goodᶜ ≤ Real.exp (-256*((historyExponent m+62)*A)))
    (hnear : ∀ hj : j < endIndex, d.NearReports hj X H) : d.LocalArcs X j g H := by
  refine ⟨?_,h.clip,h.rare,h.drift⟩
  rcases h.rows with hp | ⟨he,hp⟩
  · exact hp
  have hp' := hp.point hr hs hn hh hv hq hw hg ha hu hD hf h₁ hl ht hM hθ hp₀ hθ₀ hk hd₀ hσ hτ
    hreg hmv hhi hrare hnear
  have hm := zero_lt_one.trans_le hM
  have h' := (d.point_to_measured hreg hm hq hp').material hm hq
  exact h'.projected hmv he (zero_le_one.trans hq.low) hg.le

end Board
end Gauge
end Critical.Shield.Method.Vary
