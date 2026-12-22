import Critical.SpatialRestartPrior
import Critical.TangentDuoFlat
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentDuoPriorspatialRestartPriorFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000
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



open Shot.Backheat Room

variable {i l n f o : ℕ} {η b ε D κ c : ℝ}
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => s.grid.t (l+1)
local notation "window" => f+2+2*(4*n)
local notation "raise" => ((window)+2)*(6*n+7)
local notation "E₀" => Real.exp (c*A)*H

open Even
variable {E : Set (ℕ → Ω)} {a v : ℕ} {u γ : ℝ}
local notation "μ₀" => Measure.restrict (ν₀) (Room.frozenSafe (h₀) (level s N θ k))
local notation "entryOrder" => Board.order (window) (raise)




local instance tangentDuoPriorspatialRestartPriorSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance tangentDuoPriorspatialRestartPriorBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}





variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)

variable {r : ℕ}

open Alarm.OffBall
theorem flat_prior (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hh : 103 < m.H) (M θ : ℝ) :
    ∀ᶠ N in atTop, ∀ {A : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M), d.SafeCost → A/2 ≤ -w.1 → ‖w.2.1.2.1‖ ≤ 1 →
      ∀ {X : TangentV} {H : ℝ}, d.FlatScale X H →
      ∀ {j} (hj : j < Tangent.Radii.count N A θ),
        ∀ {E : Set (ℕ → Ω)} {u χ : ℝ} {r D f n : ℕ}, historyExponent m+61 ≤ u →
        d.PriorSlices hj X r D f n u H χ E → d.AdaptiveSlices hj X r D f n u H χ E := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp ((row_upper β M).and (cube_price M))
  filter_upwards [eventually_ge_atTop T,retention W φ m B hh] with N hL hret
  intro A s w d hs hlA hw' X H hscale j hj E u χ r D f n hu hst hx l hl hy
  obtain ⟨hC,hT'⟩ := hT A (hL.trans d.fit.low)
  obtain ⟨hhist,hrows⟩ := hst hx l hl hy
  refine ⟨?_,hrows⟩
  have hX := hscale.velocity
  have hH := hscale.nonneg
  have hσ := (balancing_norm s.pos.le hx).trans hX
  exact d.old_selected_history hhist (hret d hlA hw') hs hH hX hσ
    (fun i _ hk => hscale.all r i (hk.trans hj.le)) hu (hC d.fit) (hT' d.fit).2.1


end Board
end Gauge
end Critical.Shield.Method.Vary


