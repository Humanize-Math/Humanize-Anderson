import Critical.TransitArcGreenPointJump
import Critical.SpatialRestartPrecise
import Critical.TransitArcGreenWidth
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcGreenPricesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance arcGreenPricesSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance arcGreenPricesBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}

variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)

local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
local notation "ℓ₀" => M*Real.log N
local notation "T₀" => (2*(|M*Real.log N|+1))^4



open Shot
local notation "ind" => level s N θ


variable {e r : ℕ}


local notation "ε₀" => Real.exp (-16*A)
local notation "u₀" => (historyExponent m+61)
local notation "hop" => (4*(r+2)+3)



open Clearing

def pointPower (f n lag : ℕ) := monitorPower f n+1+((4*lag+2)*5+123)

variable {d} in
theorem Clearing.PointWatched.mono {hk : k ≤ endIndex} {hi : i ≤ k} {x : UnitTorus}
    {a b e a' b' e' : ℝ} (h : PointWatched d hk hi X x E ρ a b e)
    (ha : a ≤ a') (hb : b ≤ b') (he : e ≤ e') :
    PointWatched d hk hi X x E ρ a' b' e' := by
  obtain ⟨Y,hY,hu⟩ := h
  exact ⟨Y,hY.mono ha hb le_rfl he,hu⟩

theorem point_charges {H σ u y L : ℝ} {a lag r : ℕ}
    (hA : 4 ≤ A) (hs : 0 < σ) (hH : 0 ≤ H) (hy : y ≤ H)
    (hu : 0 ≤ u) (hu' : u ≤ A^(monitorPower f n+1))
    (hL : (a:ℝ) ≤ A) (hr : pointPower f n lag ≤ r) :
    A^(4*lag*5+123)*(y/σ) ≤ A^(pointPower f n lag)*(H/σ) ∧
    u*(A^((4*lag+2)*5+123)*(y/σ)) ≤ A^(pointPower f n lag)*(H/σ) ∧
    a*(2*(A^(pointPower f n lag)*(H/σ))) ≤ A^(r+13)*H/σ ∧
    a*(2*Real.exp ((L+43)*A)) ≤ Real.exp ((L+44)*A) ∧
    a*(2*Real.exp (-37*A)) ≤ Real.exp (-17*A) := by
  have ha : 1 ≤ A := by linarith
  have h₀' := zero_lt_one.trans_le ha
  have h₁ := div_le_div_of_nonneg_right hy hs.le
  have hh : 0 ≤ H/σ := by positivity
  have h₂ : (a:ℝ)*2 ≤ A^2 := by nlinarith only [hL,hA]
  have h₃ : (a:ℝ)*2 ≤ Real.exp A := by
    have hl := Real.add_one_le_exp (A/2)
    rw [show A=A/2+A/2 by ring,Real.exp_add]
    nlinarith only [hL,hA,hl]
  refine ⟨(mul_le_mul_of_nonneg_left h₁ (by positivity)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha (by unfold pointPower;omega)) hh),
    ?_,?_,?_,?_⟩
  · rw [←mul_assoc,pointPower,pow_add A (monitorPower f n+1)]
    exact (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu' (by positivity)) hh)
  · rw [←mul_assoc,←mul_assoc,←mul_div_assoc]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hH) hs.le
    refine (mul_le_mul_of_nonneg_right h₂ (by positivity)).trans ?_
    rw [←pow_add]
    exact pow_le_pow_right₀ ha (by omega)
  · rw [←mul_assoc]
    refine (mul_le_mul_of_nonneg_right h₃ (Real.exp_pos _).le).trans ?_
    rw [←Real.exp_add,Real.exp_le_exp]
    linarith
  rw [←mul_assoc]
  refine (mul_le_mul_of_nonneg_right h₃ (Real.exp_pos _).le).trans ?_
  rw [←Real.exp_add,Real.exp_le_exp]
  linarith only [hA]

end Board
end Gauge
end Critical.Shield.Method.Vary
