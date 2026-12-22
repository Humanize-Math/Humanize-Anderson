import Critical.SpatialWindowShift

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialWindowCostFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



local instance spatialWindowCostSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialWindowCostBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

variable {D : ℕ}
local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
local notation "range₀" => m.dependency*(⌊A⌋₊:ℝ)*Real.sqrt (t₀)



open Even.Pieces
variable {lo r : ℕ} {a₁ a₂ : ℝ}

/-- The whole perturbation carried by any selected interval can be estimated
unconditionally. All windows are then small relative to the chosen radius. -/
theorem hit_envelope (h : d.Register J j l lo D 15 a₁ a₂ X)
    (hi : lo ≤ i) (x : UnitTorus) :
    ∃ Z : (ℕ → Ω) → ℝ, Bound ν₀ 128 Z (A^(4*D+15)*a₁+2*Real.exp (-15*A)) ∧
      ∀ᵐ z ∂ν₀, ‖d.hitSum h.last X i D x z‖ ≤ ‖Z z‖ := by
  let p := d.hit_list h.last X hi D x
  let f : Links N A θ (j+1) → ℝ := fun e => (d.pairs h.last).radius e.1
  obtain ⟨ρ,hρ⟩ := (p.S.finite_toSet.image f).bddAbove
  have hb := d.offset_bill h.last X p.S p.hs p.L p.measured p.x
    (ρ:=ρ) (r₁:=0) (δ:=0) D 15 h.price h.plate h.length h.calibrated h.one h.two
    (by norm_num) p.size p.near
    (fun t e he _ _ => h.rows _ (p.after e he) (Nat.le_of_lt_succ e.1.1.1.isLt) _)
    (fun _ e he _ hu => (not_lt.mpr (show f e ≤ ρ from
      hρ (Set.mem_image_of_mem f he)) hu).elim)
  obtain ⟨F,Q,hF,hQ,he⟩ := hb
  have hc := ((hF.norm.bound (by decide)).lift _ (Pieces.project_law W)).add hQ.norm (by decide)
  refine ⟨fun z => ‖F (Pieces.project W z)‖ + ‖Q z‖,?_,?_⟩
  · rw [two_mul,←add_assoc]
    simpa only [add_zero,mul_zero,zero_add] using hc
  · rw [p.value]
    exact he.mono fun _ hz => hz.trans ((le_abs_self _).trans (Real.norm_eq_abs _).ge)

end Board
end Gauge
end Critical.Shield.Method.Vary
