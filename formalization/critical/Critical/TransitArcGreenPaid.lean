import Critical.TransitArcGreenExcess
import Critical.TransitArcGreenLocalized
import Critical.AnnulusFrozenCutBill

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcGreenPaidFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


theorem green_exponent :
    ∀ᶠ A : ℝ in atTop, ∀ {H c : ℝ}, 0 ≤ H →
      (A^(36+1))⁻¹*H + (Real.exp (c*A)*H)*Real.exp (-((c+1)*A)) ≤ (A^36)⁻¹*H := by
  have hs := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(37:ℕ)) 1
    (by norm_num)).eventually (ge_mem_nhds (show (0:ℝ) < 1 by norm_num))
  filter_upwards [hs,eventually_ge_atTop (2:ℝ)] with A he ha
  intro H c hH
  have hp : 0 < A := by linarith
  have he' : Real.exp (-A) ≤ (A^(36+1))⁻¹ := by
    rw [←one_div,le_div_iff₀ (by positivity),mul_comm]
    simpa only [Real.rpow_natCast,neg_one_mul] using he
  rw [mul_right_comm _ H,←Real.exp_add,show c*A + -((c+1)*A) = -A by ring,←add_mul]
  refine mul_le_mul_of_nonneg_right ((add_le_add le_rfl he').trans ?_) hH
  rw [←two_mul,pow_succ,mul_inv,←mul_assoc,mul_right_comm]
  exact mul_le_of_le_one_left (by positivity) (by rwa [←div_eq_mul_inv,div_le_one hp])

theorem green_paid_entry (h : d.Register J j l lo D 15 a₁ (Real.exp (L*A)) X)
    (b : d.Restarts j l lo D 15 a₁ (Real.exp (L*A)) X)
    (hm : Margin A θ D 1)
    (hh : 0 ≤ H) (hs : (σ₀) ≤ Real.exp (13*A)*H)
    (ha : (σ₀)*a₁ ≤ A^e * H)
    (hS : MeasurableSet S) (hE : MeasurableSet E)
    (ht : (ν₀).real E ≤ Real.exp (-256*((c+1)*A)))
    (hp : (A^(36+1))⁻¹*H + (Real.exp (c*A)*H)*Real.exp (-((c+1)*A)) ≤ (A^36)⁻¹*H)
    {Y : (ℕ → Ω) → ℂ} (hY : Bound ((ν₀).restrict S) 256 Y (Real.exp (c*A)*H))
    {Z : (ℕ → Ω) → ℝ}
    (hz : d.NextCost h.last X l lo D a₁ (Real.exp (L*A)) 15 Z)
    (hy : ∀ᵐ z ∂(ν₀).restrict S, z ∉ E → ‖Y z‖ ≤ (σ₀)*‖Z z‖) :
    GreenPieces W ((ν₀).restrict S) (sensorRadius s l) Y (A^(overhead θ D + e)*H)
      (Real.exp ((L+14)*A)*H) ((A^36)⁻¹*H) := by
  refine GreenPieces.recover hS hE ht hY (d.paid_cut h b hm hh hs ha hS hz ?_) hp
  filter_upwards [hy] with z h'
  rw [norm_norm]
  exact h'

end Board
end Gauge
end Critical.Shield.Method.Vary
