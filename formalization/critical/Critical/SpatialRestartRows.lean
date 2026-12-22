import Critical.SpatialRestartLocalized

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialRestartRowsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




local instance spatialRestartRowsSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialRestartRowsBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}





variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)


local notation "π₀" => coord (endLevel+1)
local notation "ε₀" => Real.exp (-16*A)
variable {χ : ℝ}

/-- The earlier projection and the linear response to the new noise are
tested separately. The projection retains the actual centering operator. -/
def RowCheck (hk : k < endIndex) (X : TangentV) (l lo D : ℕ)
    (u a₁ χ : ℝ) (x : UnitTorus) :=
  ∃ i, lo ≤ i ∧ ∃ hi : i ≤ k, ∃ E, MeasurableSet E ∧
    (ν₀).real E ≤ Real.exp (-256*((historyExponent m+63)*A)) ∧
    d.ShortResponse hk.le X i D x E (Real.exp (rowRate θ χ*A)) (Real.exp (-42*A)) ∧
    Allowance W (sensorRadius s l) 128 (d.earlierSlice hk.le hi X x)
      a₁ (Real.exp ((u-15)*A)) (ε₀) ((ε₀)/2)

def RowChecks (j l lo D : ℕ) (u a₁ χ : ℝ) (X : TangentV) :=
  ∀ k, j-depth θ ≤ k → k ≤ j → ∀ hk : k < endIndex, ∀ x, d.RowCheck hk X l lo D u a₁ χ x

theorem restart_checked
    (h : d.Register J j l lo D 16 a₁ (Real.exp ((u-15)*A)) X)
    (hχ : 0 < χ)
    (hp : 2*(Real.exp (rowRate θ χ*A)*A^(4*D+16)) ≤ Real.exp (2*rowRate θ χ*A))
    (hu : rowCost β M N ≤ Real.exp (5*A))
    (hn : annularGain A 128 ≤ Real.exp (13*A))
    (hg : ∀ l ≤ s.grid.k, (Room.motionBudget s:ℝ)*
      ‖(h₀).combined (π₀) l‖ ≤ (β/2)^2 * Shot.speed m A)
    (b : d.RowChecks j l lo D u a₁ χ X) :
    d.Restarts j l lo D 15 (strip χ A*a₁) (Real.exp ((u-14)*A)) X := by
  refine d.row_restart hχ h ?_ hp
  intro k hk hk' hk₀ x
  obtain ⟨i,hl,hi,E,hm,he,hb,hc⟩ := b k hk hk' hk₀ x
  exact d.row_localized hk₀ hi hl x (d.shortLine_crude hk₀.le hu hg x)
    (Real.exp_pos _).le hn hm he hb hc

end Board
end Gauge
end Critical.Shield.Method.Vary
