import Critical.AnnulusFrozenListPrice
import Critical.AnnulusBallSpread
import Critical.AnnulusFrozenLedger
import Critical.AnnulusEvenCell
import Critical.AnnulusHeatCondition

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFrozenIterateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




local instance annulusFrozenIterateSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annulusFrozenIterateBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}





variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)
local notation "tariff" => amount A θ D j


/-- Only the last bounded number of levels enter this restart. -/
def Restarts (j l lo D : ℕ) (H a₁ a₂ : ℝ) (X : TangentV) :=
  ∀ k, j-depth θ ≤ k → k ≤ j → ∀ hk : k < endIndex, ∀ t,
    d.NextCost hk.le X l lo D a₁ a₂ H (d.normalizedRow hk X t)

def overhead (θ : ℝ) (D : ℕ) := (5*D+17)*(depth θ+2)

theorem recurrent_price (h : d.Register J j l lo D H a₁ a₂ X)
    (b : d.Restarts j l lo D H a₁ a₂ X) {k : ℕ} (hk : k ≤ j+1) :
    ∀ i, j-depth θ ≤ i → i < k → ∀ hi : i < endIndex, ∀ t,
      Bill W (R₀) a₁ a₂ (loss) ((tariff) k) (d.normalizedRow hi X t) := by
  induction k with
  | zero => intro i _ hi; omega
  | succ k ih =>
    have hp : 1 ≤ A := by linarith only [s.large]
    have hb := (Real.exp_pos _).le.trans h.two
    have hr := (Real.exp_pos (-H*A)).le
    have hu := ih (Nat.le_of_succ_le hk)
    intro i hi h' hi' t
    rcases (Nat.le_of_lt_succ h').eq_or_lt with he|hl
    · subst i
      have hh := d.next_price h (Nat.le_of_succ_le hk) (b k hi (by omega) hi' t) hu
      rw [show (tariff) (k+1) = A^(5*D+17)*(tariff) k by
        unfold amount
        rw [show k+1-(j-depth θ) = k-(j-depth θ)+1 by omega,pow_succ']]
      exact hh
    exact (hu i hi hl hi' t).mono h.one hb hr
      (pow_le_pow_right₀ (one_le_pow₀ hp) (Nat.sub_le_sub_right (Nat.le_succ k) _))

theorem terminal_price (h : d.Register J j l lo D H a₁ a₂ X)
    (b : d.Restarts j l lo D H a₁ a₂ X)
    {Z : (ℕ → Ω) → ℝ} (hz : d.NextCost h.last X l lo D a₁ a₂ H Z) :
    Bill W (R₀) a₁ a₂ (loss) (A^(overhead θ D)) Z := by
  have hh := d.next_price h (le_refl _) hz (d.recurrent_price h b le_rfl)
  have hp : 1 ≤ A := by linarith only [s.large]
  refine hh.mono h.one ((Real.exp_pos _).le.trans h.two) (Real.exp_pos _).le ?_
  unfold amount overhead
  rw [←pow_succ',pow_mul]
  exact pow_le_pow_right₀ (one_le_pow₀ hp) (by omega)
end Board
end Gauge
end Critical.Shield.Method.Vary
