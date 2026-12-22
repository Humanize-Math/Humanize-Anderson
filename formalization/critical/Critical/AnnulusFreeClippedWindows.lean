import Critical.AnnulusFreeClippedSlices

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFreePointClippedWindowsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000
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

local instance annulusFreePointClippedWindowsSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annulusFreePointClippedWindowsBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical


open Metric

open Even FreeSum

local notation "ℓ₀" => M*Real.log N




def RareClips (X : TangentV) (j : ℕ) : Prop :=
  ∀ hj : j < endIndex, ∀ᵐ t ∂(volume : Measure UnitTorus),
    ∀ i : FreeSum.Cell (Tangent.Radii.order N A θ j), d.clip_test hj X t i

def AdmissibleClips (X : TangentV) (j : ℕ) (H : ℝ) : Prop :=
  d.RowClips X j H ∨ d.RareClips X j

variable {d}
theorem SavedWindows.with_projection [NeZero (ord)] (h : d.SavedWindows X j H)
    (hclip : d.AdmissibleClips X j H) (hmv : MovingProbes m)
    (hj : j < endIndex)
    (hp : GreenSum.Room N θ (GreenSum.roomCost β))
    (hr : Regime C N θ) (hb : d.RowBudget) (hn : 64 ≤ N) (hh : 0 ≤ H)
    (ht : θ ≤ 1/100000000) (hq : 4096 ≤ allowance N θ)
    (hshort : Shortage N θ M) (hm : d.Retention) (ha : d.SafeCost)
    (hhi : d.Higher X 256 H (historyExponent m+52))
    (hf : ‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H)
    (he : (ν₀).real d.goodᶜ ≤ Real.exp (-256*((historyExponent m+62)*A)))
    (hu : (d.exactView hj hp).envelope ≤ 8*N^(1/1000:ℝ)) :
    let v := d.exactView hj hp
    let R := (load₀).D j X + reserve N H/2
    ∀ᵐ t ∂(volume : Measure UnitTorus),
    let hit := Row (OffBall.regions W).completed t (256*(1+|M|)*Real.log N/(ord:ℝ))
      (allowance N θ*R/8) (n:=ord)
    let G := fun i z => Shot.factor A (r₀) w.2.1.2.1 X * d.rowValue hj X t i z
    hit G → ∃ Y : C₁ → (ℕ → Ω) → ℝ, hit Y ∧
    (∀ i, eLpNorm (fun z => Y i z - G i z) 2 (ν₀) ≤ ENNReal.ofReal ((N^θ)⁻¹*R)) ∧
    (∀ i, Measurable (fun z => v.cellMean (ℓ₀) t (d.readRoot hj.le X z) i) →
      Bill (d.pointLaw (j+1)) (fun z => v.cellMean (ℓ₀) t (d.readRoot hj.le X z) i - Y i z)
        (((reserve N H/2)/(2+4*v.envelope))/8)) := by
  intro v R
  rcases hclip with hclip|hclip
  · filter_upwards [h.cells hclip hmv hj hp hr hb hn hh ht hq hshort hm hhi hf he hu]
      with t h₁
    intro hit G hG
    refine ⟨G,hG,?_,h₁⟩
    intro i
    simp
  filter_upwards [hclip hj] with t h₁
  intro hit G _
  obtain ⟨h₂,h₃,h₄⟩ := d.uncut_cells hj hp hr hmv hn hh ht hshort hq hb hm ha hhi hf he hu
    t (h hj t) h₁
  exact ⟨d.uncutRead hj X t,h₂,h₃,fun i _ => h₄ i⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
