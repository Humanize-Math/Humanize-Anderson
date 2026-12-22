import Critical.AnnulusEvenFactor

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularPointSumFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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





omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem bill_price (ha : s.Account (Real.exp (2*A))) {c : ℝ} (hc : 10 ≤ c) :
    kineticCost s + Real.exp (c*A) ≤ Real.exp ((c+1)*A) := by
  have he := s.large
  have hp := s.pos
  have h₁ : 1 ≤ Real.exp (8*A) := Real.one_le_exp_iff.mpr (by positivity)
  have h₂ : 24 ≤ Real.exp A := by linarith only [he,Real.add_one_le_exp A]
  have h₃ : q.setup.potential/s.startTime ≤ Real.exp (8*A) := by
    refine ha.spread.trans_eq ?_
    rw [←Real.exp_nat_mul]
    push_cast
    ring_nf
  have h₄ : kineticCost s ≤ Real.exp (c*A) := by
    refine le_trans (show kineticCost s ≤ 24*Real.exp (8*A) by
      unfold kineticCost
      linarith only [h₁,h₃,q.setup.short]) ?_
    refine (mul_le_mul_of_nonneg_right h₂ (Real.exp_pos _).le).trans ?_
    rw [←Real.exp_add,Real.exp_le_exp]
    linarith only [hp,mul_le_mul_of_nonneg_right hc hp.le]
  rw [add_mul,one_mul,Real.exp_add]
  exact ((add_le_add h₄ le_rfl).trans_eq (mul_two _).symm).trans
    (mul_le_mul_of_nonneg_left (by linarith only [h₂]) (Real.exp_pos _).le)

theorem count_length (θ : ℝ) :
    ∀ᶠ N in atTop, ∀ {A}, Fit N A θ → (Tangent.Radii.count N A θ : ℝ) ≤ A := by
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop (2/θ))] with N hn
  intro A h
  have hl := Real.log_pos h.positive
  refine h.duration.trans ((mul_le_mul_of_nonneg_right hn
    (div_nonneg (zero_le_one.trans h.positive.le) hl.le)).trans ?_)
  rw [mul_div_cancel₀ _ hl.ne']
  exact h.low

theorem bill_exp {A c x t : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) (hA : 1 ≤ A)
    (hk : (k:ℝ) ≤ A) (ht : 0 ≤ t) (hu : t ≤ Real.exp (x*A)) {Y Z : ℝ} (hZ : 0 ≤ Z)
    (hy : Y ≤ Real.exp (c*A)) :
    Y*Z*t^k ≤ Real.exp ((c+x)*A^2)*Z := by
  rw [mul_right_comm _ Z]
  refine mul_le_mul_of_nonneg_right ((mul_le_mul hy
    (pow_le_pow_left₀ ht hu _) (by positivity) (Real.exp_pos _).le).trans ?_) hZ
  rw [←Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
  have h₁ : 0 ≤ A := zero_le_one.trans hA
  linarith only [mul_le_mul_of_nonneg_left (le_self_pow₀ hA (by decide : 2 ≠ 0)) hc,
    mul_le_mul_of_nonneg_right hk (mul_nonneg hx h₁)]

end Board
end Gauge
end Critical.Shield.Method.Vary
