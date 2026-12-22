import Critical.TransitArcGreenPaid
import Critical.TransitArcGreenHigh

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcGreenInputFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



def greenTicket (hj : j < endIndex) (X : TangentV) (l lo D : ℕ)
    (a₁ L : ℝ) (E : Set (ℕ → Ω)) (Y : (ℕ → Ω) → ℂ) : Prop :=
  ∃ Z : (ℕ → Ω) → ℝ, d.NextCost (k:=j+1) hj X l lo D a₁ (Real.exp (L*A)) 15 Z ∧
    ∀ᵐ z ∂d.pointLaw (j+1), z ∉ E → ‖Y z‖ ≤ scaling w A (r₀) X * ‖Z z‖

theorem green_local_rows (h : d.Register J j l lo D 15 a₁ (Real.exp (L*A)) X)
    (b : d.Restarts j l lo D 15 a₁ (Real.exp (L*A)) X)
    (hm : Margin A θ D 1)
    (hh : 0 ≤ H) (hs : (σ₀) ≤ Real.exp (13*A)*H)
    (ha : (σ₀)*a₁ ≤ A^e * H)
    (hr : Regime C N θ) (ht : d.Retention)
    (h₂ : d.Higher X 256 H (historyExponent m+52))
    (hf : ‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H)
    (hrep : d.FrozenSurvey (j+1) f n u γ c E) (hc : historyExponent m+44 ≤ c)
    (hp : (A^(36+1))⁻¹*H + (Real.exp ((historyExponent m+54)*A)*H)*
      Real.exp (-((historyExponent m+54+1)*A)) ≤ (A^36)⁻¹*H)
    (hY : ∀ p : PT,
      d.greenTicket h.last X l lo D a₁ L E
        (fun z => Reading.report (d.site h.last.le).positive (d.current (k:=j+1) h.last.le h.last X z) p) ∧
      d.greenTicket h.last X l lo D a₁ L E (d.sampleEntry (j:=j+1) h.last X p)) :
    d.LocalRows h.last X (sensorRadius s l) H (L+14) (overhead θ D + e) := by
  let S := (h₀).safe (level s N θ (j+1))
  have hS : MeasurableSet S := (h₀).safe_meas (s.scheduled d.fit d.small h.last).bound
  have he : (ν₀).real E ≤ Real.exp (-256*((historyExponent m+54+1)*A)) := by
    refine hrep.tail.trans (Real.exp_le_exp.mpr ?_)
    exact mul_le_mul_of_nonpos_left
      (mul_le_mul_of_nonneg_right (by linarith only [hc]) s.pos.le) (by norm_num)
  intro p
  obtain ⟨h₁,h₃⟩ := d.green_pair_high h.last hr ht h₂ hf p
  obtain ⟨⟨Y,hY,hY'⟩,⟨Z,hZ,hZ'⟩⟩ := hY p
  exact ⟨d.green_paid_entry h b hm hh hs ha hS hrep.measurable he hp h₁ hY hY',
    d.green_paid_entry h b hm hh hs ha hS hrep.measurable he hp h₃ hZ hZ'⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
