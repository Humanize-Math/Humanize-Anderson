import Critical.AnnulusBallStats
import Critical.TransitHeatPrepared

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularBallPlanFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 190000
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

open Alarm.OffBall

variable {E E' : Set (ℕ → Ω)} {i l f n a : ℕ} {u η : ℝ}

theorem tickets_extend (hk : k ≤ endIndex) (hp : d.Tickets hk X l f n a u H E) (he : E ⊆ E') :
    d.Tickets hk X l f n a u H E' := by
  intro i hi hl hu hv
  obtain ⟨hb,F,hF,h⟩ := hp i hi hl hu hv
  refine ⟨?_,F,hF,h.mono (fun _ hz hx => hz fun h => hx (he h))⟩
  intro x
  obtain ⟨G,hG,hp,h⟩ := hb x
  exact ⟨G,hG,hp,h.mono fun _ hz hx => hz fun h => hx (he h)⟩

def PreparedAt (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B η : ℝ) :=
  ∃ b K C : ℝ, 0 ≤ b ∧ ∀ o n : ℕ, ∀ᶠ A in atTop, ∀ (s : Gauge W φ m B A),
    ∃ (ε D κ : ℝ) (l : ℕ), 0 ≤ ε ∧ PreparedWindow s o n b K η C ε D κ l

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem prepared_at (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (q : Plan β) (B : ℝ) {b : ℝ} (hb : 0 < b) (K : ℝ)
    (hη : 0 ≤ η) :
    ∃ L, ∀ {m : Method q.setup}, L ≤ m.C → (∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r b K) →
    Alarm.Family m → PreparedAt W φ m B η := by
  obtain ⟨L,hL⟩ := prepare_window W φ q B hb K hη
  refine ⟨L,?_⟩
  intro m hm he h
  obtain ⟨C,_,hp⟩ := hL hm he h
  exact ⟨b,K,C,hb.le,hp⟩

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem board_activation (hk : k ≤ endIndex)
    (ha : (h₀).Activation (level s N θ k) (Real.exp ((12/5)*Real.log ((rad) k)))) :
    (h₀).Activation (level s N θ k) (Real.exp (-(1/50)*A)) := by
  intro i hi x
  refine (ha i hi x).trans (Real.exp_le_exp.mpr ?_)
  linarith only [d.radius_upper hk,s.pos]

end Board
end Gauge
end Critical.Shield.Method.Vary

