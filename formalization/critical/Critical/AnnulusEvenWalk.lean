import Critical.AnnulusEvenReduce

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularPointWalkFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 120000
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



private theorem cone {x y b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hb : 0 ≤ b) (k : ℕ) :
    x*(y*(b*(1+x*y)^k)) ≤ b*(1+x*y)^(k+1)-b := by
  have ha : b ≤ b*(1+x*y)^k := le_mul_of_one_le_right hb (one_le_pow₀ (show 1 ≤ 1+x*y from
    le_add_of_nonneg_right (mul_nonneg hx hy)))
  rw [pow_succ]
  linarith only [ha]

def multiplier (β M N A C : ℝ) :=
  1 + (C * annularGain A 64) * rowCost β M N

theorem multiplier_one (β M N A : ℝ) (hc : 0 ≤ C) :
    1 ≤ multiplier β M N A C := le_add_of_nonneg_right
      (mul_nonneg (mul_nonneg hc (annularGain_nn _ _)) (rowCost_nn _ _ _))

theorem walk_128 (X : TangentV) (ht : d.JetCap X K) (hK : 0 ≤ K) (hc : 0 ≤ C)
    (hg : ∀ l ≤ s.grid.k, (Room.motionBudget s:ℝ)*
      ‖(h₀).combined (coord (endLevel+1)) l‖ ≤ C)
    (hk : k ≤ endIndex) (l : ℕ) (hl : l ≤ s.grid.k) :
    let b := initialBill s (forward (r₀) w.2.1.2.1 X) K
    Even.Capped ν₀ 128 (d.U hk X l) (b*(multiplier β M N A C)^k - b) := by
  let b := initialBill s (forward (r₀) w.2.1.2.1 X) K
  let t := multiplier β M N A C
  have hb : 0 ≤ b := mul_nonneg (add_nonneg (kineticCost_nn s) hK) (norm_nonneg _)
  have ht₁ : 1 ≤ t := multiplier_one _ _ _ _ hc
  change Even.Capped _ _ _ (b*t^k - b)
  induction k using Nat.strong_induction_on generalizing l with
  | h k ih =>
    cases k with
    | zero =>
      have hz := d.response_128 hk X hc le_rfl hg
        (fun i hi => False.elim (Nat.not_lt_zero i hi)) l hl
      simpa only [pow_zero,mul_one,sub_self,mul_zero] using hz
    | succ k =>
      have hR := rowCost_nn β M N
      have ha := mul_nonneg hc (annularGain_nn A 64)
      refine (d.response_128 hk X hc
        (mul_nonneg hR (mul_nonneg hb (pow_nonneg (zero_le_one.trans ht₁) k))) hg ?_ l hl).mono
          (cone ha hR hb k)
      intro i hi u
      let p := s.scheduled d.fit d.small (hi.le.trans hk)
      have hh := ih i hi (hi.le.trans hk) _ p.bound
      refine (d.row_reduce hk X hi ht hh u).mono ?_
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hR)
        (Shot.factor_pos _ _ _ _).le
      change b + (b*t^i-b) ≤ b*t^k
      rw [←add_sub_assoc,add_comm b,add_sub_cancel_right]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht₁ (Nat.le_of_lt_succ hi)) hb

end Board
end Gauge
end Critical.Shield.Method.Vary
