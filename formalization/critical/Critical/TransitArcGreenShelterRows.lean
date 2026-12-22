import Critical.TransitArcGreenSlot
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcGreenShelterRowsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Even.Pieces
variable {lo D e : ℕ} {a₁ : ℝ} {S : Set (ℕ → Ω)}
local notation "active₀" => Room.frozenSafe (h₀) (level s N θ (j+1))
local notation "ν₁" => Measure.restrict (ν₀) (active₀)


local notation "ind" => level s N θ
variable {r : ℕ}

/-- Keep the actual sensor radius. A weaker existential bound on the
radius is insufficient for a shelter starting several levels earlier. -/
theorem shelter_rows (hj : j < endIndex) (hw : w ∈ Plate β J A) (hr : Regime C N θ)
    (ht : d.Retention) (hs : d.SafeCost) (hcal : d.Certified)
    (hn : ((j+1:ℕ):ℝ) ≤ A) (hm : |M| ≤ A)
    (hL : 10 ≤ L) (hp : Price A D 15 ∧ Margin A θ D 1)
    (hex : ∀ {H c : ℝ}, 0 ≤ H →
      (A^(36+1))⁻¹*H + (Real.exp (c*A)*H)*Real.exp (-((c+1)*A)) ≤ (A^36)⁻¹*H)
    (hX : d.FlatScale X H)
    (hrep : d.FrozenSurvey (j+1) f n u γ c E) (hc : historyExponent m+44 ≤ c)
    (hb : d.GreenChecks hj X r D o H L E)
    (hY : scaling w A (r₀) X ≤ Real.exp (13*A)*H →
      d.Higher X 256 H (historyExponent m+52))
    (hx : forward (r₀) w.2.1.2.1 X ≠ 0)
    (hlate : A^(28+o)*s.startTime < (rad j)^2) :
    d.LocalRows hj X (sensorRadius s (ind j)) H (L+14) (overhead θ D + (r+13)) := by
  have ha := d.fit.positive.le.trans d.fit.low
  have hσ := (balancing_norm s.pos.le hx).trans hX.velocity
  have hl := d.level_inside hr hj
  have he : A^o*s.grid.t 0 < s.grid.t (ind j+1) := by
    rw [s.grid.start]
    exact ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha (Nat.le_add_left o 28))
      s.startTime_pos.le).trans_lt hlate).trans_le
        (d.level_square hj.le le_rfl (d.restart_level_open hj.le))
  obtain ⟨hb',hy⟩ := hb hx he
  have h := d.retained_register (r:=r) ht hs hj hl hw hn (fun i _ => hcal i) hm hL
    hX.nonneg hX.velocity hσ hp.1
    (fun i _ hi => (hX.readings i (hi.trans hj.le)).trans
      (le_mul_of_one_le_left hX.nonneg (one_le_pow₀ ha)))
  have ha₁ : (σ₀)*(A^(r+13)*H/(σ₀)) ≤ A^(r+13)*H := by
    have hh : 0 < (σ₀) := Shot.factor_pos _ _ _ _
    field_simp
  exact d.green_local_rows h hb' hp.2 hX.nonneg hσ ha₁ hr
    ht (hY hσ) hX.velocity hrep hc (hex hX.nonneg) hy

end Board
end Gauge
end Critical.Shield.Method.Vary
