import PaperAlignment.ShapeJumpGuard

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance shapeJumpOpeningFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance shapeJumpOpeningSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance shapeJumpOpeningBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}


attribute [local instance] Room.dual

theorem shapeOpening (hj : j < endIndex) (hl : l < level (F₀.pinned rₛ) N θ (j+1))
    (ha : (h₀).Activation (level (F₀.pinned rₛ) N θ (j+1)) (Real.exp (-(1/50)*A)))
    (hp : RateProbes (F₀.pinned rₛ) K) (hm : sensorCost q K ≤ A) (hq : q.setup.potential+3 ≤ A)
    (ht : t₀ ≤ A^o * (F₀.pinned rₛ).grid.t 0) (hh : 0 ≤ H)
    (hv : ‖kinetic (forward (r₀) w.2.1.2.1 X).2.1‖ ≤ A^a*H)
    (hi : Capped ν₀ 256 (inputJet (h₀) (r₀) X l) (A^a*H/(F₀.pinned rₛ).startTime))
    (hf : Capped ν₀ 256 (fedValue d hj X l) (A^a*H/(F₀.pinned rₛ).startTime))
    (he : 7^4*(A^(o+a+2)*(Real.exp (A/25600)*H)*Real.exp (-(A/12800))) ≤ (A^32)⁻¹*H) :
    d.shapePrice hj X l H c := by
  have ht' := (F₀.pinned rₛ).startTime_pos
  have ha' := (F₀.pinned rₛ).pos
  have hf' := (F₀.pinned rₛ).grid.pos (l+1)
  have hc := sensorCost_nn q K
  have hc' := q.setup.bound
  obtain ⟨Y,hY,hy⟩ := d.shapeEnvelope hj (hl.trans_le ((F₀.pinned rₛ).scheduled d.fit d.small hj).bound)
    hp (mul_le_mul_of_nonneg_right hv (F₀.pinned rₛ).reserve_pos.le) hi hf
  refine d.shapePriceUniform hj hl ha (hY.mono ?_) (ae_restrict_of_ae hy) he
  rw [(F₀.pinned rₛ).grid.start] at ht
  change t₀ ≤ A^o * (F₀.pinned rₛ).startTime at ht
  unfold Gauge.reserve
  refine (mul_le_mul (mul_le_mul hm ht hf'.le ha'.le) le_rfl (by positivity)
    (by positivity)).trans ?_
  refine le_trans (b := A^(o+a+2)*H) ?_
    (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hh (Real.one_le_exp_iff.mpr (by positivity))) (by positivity))
  rw [pow_add,pow_add]
  have htmp := mul_le_mul_of_nonneg_right hq (by positivity : 0 ≤ A*A^o*A^a*H)
  field_simp [ht'.ne']
  rw [div_le_iff₀ ht']
  linarith only [mul_le_mul_of_nonneg_right htmp ht'.le]


end Board
end Gauge
end Critical.Shield.Method.Vary
end
