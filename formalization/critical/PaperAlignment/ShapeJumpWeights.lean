import PaperAlignment.ShapeJumpRetained

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance shapeJumpWeightsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {F₀ : ShapeGauges W φ ψ m B A} {rₛ : Set.Icc (0:ℝ) 1} {j : ℕ}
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
open ShapeGauges
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board (F₀.pinned rₛ) w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData

open Tangent.Match

local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
variable {g H : ℝ} {X : TangentV}

open scoped ENNReal

local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus

variable {k : ℕ}

local notation "endLevel" => F₀.grid.firstFace (-Critical.Budget.a*A)

open Shot.Backheat Room

variable {i l n f o : ℕ} {η b ε D κ c : ℝ}
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => F₀.grid.t (l+1)
local notation "window" => f+2+2*(4*n)
local notation "raise" => ((window)+2)*(6*n+7)
local notation "E₀" => Real.exp (c*A)*H

open Even
variable {E : Set (ℕ → Ω)} {a v : ℕ} {u γ : ℝ}
local notation "μ₀" => Measure.restrict (ν₀) (Room.frozenSafe (h₀) (level (F₀.pinned rₛ) N θ k))
local notation "entryOrder" => Board.order (window) (raise)

local instance shapeJumpWeightsSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance shapeJumpWeightsBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}

local notation "load₀" => Tangent.Match.ShapeSolve.Sensor.rows (shapeSensor d.room d.fit d.small (upperValue d))
private theorem nearby_weight (p : Tangent.Budget) (ha : 1 ≤ A)
    (hg : 1 ≤ p.a) (hc : p.A ≤ A) (hj : j ≤ p.J) (hk : k ≤ j) :
    p.W k ≤ A^(j-k)*p.W j := by
  induction j with
  | zero =>
    have : k = 0 := by omega
    subst k
    simp
  | succ j ih =>
    rcases eq_or_lt_of_le hk with rfl|hk
    · simp
    have hu := p.weight j (Nat.le_of_succ_le hj)
    have hv := p.weight _ hj
    have he := (le_mul_of_one_le_left hu.le hg).trans ((p.force j hj).trans
      (mul_le_mul_of_nonneg_right hc hv.le))
    refine (ih (Nat.le_of_succ_le hj) (Nat.le_of_lt_succ hk)).trans ?_
    rw [show j+1-k=j-k+1 by omega,pow_succ,mul_assoc]
    exact mul_le_mul_of_nonneg_left he (pow_nonneg (zero_le_one.trans ha) _)

theorem shapeNearbyCharge (h : Regime C N θ) (hg : 0 < w.2.1.2.1)
    (hq : w.2.1.2.1^2*N ≤ 64) (x X : TangentV) (hj : j ≤ endIndex)
    {r : ℕ} (hi : j-r ≤ k) (hk : k ≤ j) :
    let z := h.geometry d.fit hg hq
    let p := z.budget h.ready
    (load₀).D k X ≤ A^r * (p.W j * (Readings.size z.size x + peak p ((load₀).series X))) := by
  intro z p
  have ha := d.fit.positive.le.trans d.fit.low
  have hu : p.A ≤ A := by
    refine le_trans (b:=N) ?_ d.fit.low
    exact (le_self_pow₀ p.large (by decide : 10 ≠ (0:ℕ))).trans
      (z.small.trans (Real.rpow_le_self_of_one_le d.fit.positive.le (by norm_num)))
  have ht := nearby_weight p ha z.factor hu hj hk
  have hw : p.W k ≤ A^r * p.W j :=
    ht.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha (by omega)) (p.weight _ hj).le)
  have he := Blocks.le_peak (p := p) (s := (load₀).series X) 0 (Nat.zero_le _)
  rw [p.origin,mul_one] at he
  have hp := (show 0 ≤ (load₀).D 0 X from ENNReal.toReal_nonneg).trans he
  have hl := Blocks.le_peak (p := p) (s := (shapeSensor d.room d.fit d.small (upperValue d)).rows.series X) k (hk.trans hj)
  have hz : 0 ≤ z.size := by
    change 0 ≤ w.2.1.2.1 * N^(-1/50:ℝ)
    have hn := zero_lt_one.trans_le h.ready.large
    positivity
  have hm : 0 ≤ Readings.size z.size x :=
    add_nonneg (mul_nonneg (abs_nonneg _) hz) (expense_nonneg _ _ _)
  refine hl.trans ?_
  rw [←mul_assoc,mul_comm (A^r*p.W j)]
  exact mul_le_mul (le_add_of_nonneg_left hm) hw (p.weight _ (hk.trans hj)).le (add_nonneg hm hp)


end Board
end Gauge
end Critical.Shield.Method.Vary
end
