import Critical.AnnulusFrozenSchedule
import Critical.AnnulusBallSpread
import Critical.AnnulusFrozenLedger
import Critical.AnnulusEvenCell
import Critical.AnnulusHeatCondition

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFrozenListPriceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




local instance annulusFrozenListPriceSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annulusFrozenListPriceBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}





variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)
local notation "tariff" => amount A θ D j

/-- Only the earlier cells whose physical radius exceeds the target
ball need an inductive bound. -/
theorem list_price (h : d.Register J j l lo D H a₁ a₂ X)
    (hk : k ≤ j+1) {Z : (ℕ → Ω) → ℝ}
    (b : d.WindowList (hk.trans h.last) X lo D Z)
    (hist : ∀ i, j-depth θ ≤ i → i < k → ∀ hi : i < endIndex, ∀ t,
      Bill W (R₀) a₁ a₂ (loss) ((tariff) k) (d.normalizedRow hi X t)) :
    Bill W (R₀) a₁ a₂ (loss) (A^(4*D+16)*(tariff) k) Z := by
  have ha : 4 ≤ A := by linarith only [s.large]
  have hb : 0 ≤ a₂ := (Real.exp_pos _).le.trans h.two
  have hu : 1 ≤ (tariff) k := one_le_pow₀ (one_le_pow₀ (by linarith))
  have hv := zero_lt_one.trans_le hu
  have h₁ := h.one
  have hn := (Nat.cast_le.mpr hk).trans h.length
  have he := b.value
  dsimp only at he
  rw [he]
  refine Bill.motion ha h.one hb (Real.exp_pos _).le hu ?_
  refine d.offset_bill (hk.trans h.last) X b.S b.hs b.L b.measured b.x D H h.price
    h.plate hn (fun i hi => h.calibrated i (hi.trans_le hk))
    (mul_nonneg hv.le h.one) (h.two.trans (le_mul_of_one_le_left hb hu))
    (add_nonneg (mul_nonneg hv.le (Real.exp_pos _).le) (mul_nonneg hv.le (Real.exp_pos _).le))
    b.size b.near ?_ ?_
  · intro t i hi _ _
    have hi' := i.1.1.1.isLt.trans_le hk
    have hh := h.rows i.1.1.1 (b.after _ hi) (Nat.le_of_lt_succ hi') (place i.1 t)
    rw [d.kept X hi'] at hh
    rw [d.kept X i.1.1.1.isLt]
    exact hh.mono (le_mul_of_one_le_left h₁ hu)
  intro t i _ _ hl
  have hh := d.late_depth h.last h.slot hk i.1 hl
  exact hist i.1.1.1 (by omega) i.1.1.1.isLt _ _

theorem next_price (h : d.Register J j l lo D H a₁ a₂ X)
    (hk : k ≤ j+1) {Z : (ℕ → Ω) → ℝ}
    (b : d.NextCost (hk.trans h.last) X l lo D a₁ a₂ H Z)
    (hist : ∀ i, j-depth θ ≤ i → i < k → ∀ hi : i < endIndex, ∀ t,
      Bill W (R₀) a₁ a₂ (loss) ((tariff) k) (d.normalizedRow hi X t)) :
    Bill W (R₀) a₁ a₂ (loss) (A^(5*D+17)*(tariff) k) Z := by
  obtain ⟨U,T,hU,⟨b⟩,hz⟩ := b
  have hp := s.pos
  have ha : 1 ≤ A := by linarith only [s.large]
  have hb := (Real.exp_pos _).le.trans h.two
  have hr := (Real.exp_pos (-H*A)).le
  have hm := (d.list_price h hk b hist).scale (pow_nonneg hp.le D)
  have hc : 1 ≤ A^D*(A^(4*D+16)*(tariff) k) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ ha) (one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ ha) (one_le_pow₀ (one_le_pow₀ ha)))
  refine ((hU.mono h.one hb hr hc).combine hm ?_).mono h.one hb hr ?_
  · filter_upwards [hz] with z hq
    simpa only [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hp.le D) (norm_nonneg _))] using hq
  rw [← mul_assoc (A^D),← pow_add,← mul_assoc,
    show 5*D+17 = D+(4*D+16)+1 by omega,pow_succ A (D+(4*D+16))]
  exact mul_le_mul_of_nonneg_right ((mul_comm _ _).le.trans
    (mul_le_mul_of_nonneg_left (by linarith only [s.large]) (by positivity)))
    (zero_le_one.trans (one_le_pow₀ (one_le_pow₀ ha)))

end Board
end Gauge
end Critical.Shield.Method.Vary
