import Critical.AnnulusEvenFull

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularPointSmallFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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






theorem fraction_length (θ : ℝ) {c x ε : ℝ} (hx : 0 ≤ x) (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ {A}, Fit N A θ → ∀ {k : ℕ}, k ≤ Tangent.Radii.count N A θ →
      c*A + (k:ℝ)*(x*A) ≤ ε*A^2 := by
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop (2/θ*x/(ε/2))),
    eventually_ge_atTop (c/(ε/2))] with N hn hn'
  intro A h k hk
  have hp := zero_lt_one.trans h.positive
  have hl := Real.log_pos h.positive
  have ha := hp.trans_le h.low
  have h₁ := (div_le_iff₀ (half_pos hε)).mp (hn'.trans h.low)
  have h₂ : (k:ℝ)*x ≤ (ε/2)*A := by
    refine (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hk).trans h.duration) hx).trans ?_
    have he := (div_le_iff₀ (half_pos hε)).mp hn
    calc
      _ = (2/θ*x)*(N/Real.log N) := by ring
      _ ≤ (Real.log N*(ε/2))*(N/Real.log N) :=
        mul_le_mul_of_nonneg_right he (div_nonneg hp.le hl.le)
      _ = (ε/2)*N := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h.low (half_pos hε).le
  linarith only [mul_le_mul_of_nonneg_right h₁ ha.le,mul_le_mul_of_nonneg_right h₂ ha.le]

theorem bill_small {A c x t ε : ℝ}
    (hk : c*A + (k:ℝ)*(x*A) ≤ ε*A^2) (ht : 0 ≤ t) (hu : t ≤ Real.exp (x*A))
    {Y Z : ℝ} (hZ : 0 ≤ Z) (hy : Y ≤ Real.exp (c*A)) :
    Y*Z*t^k ≤ Real.exp (ε*A^2)*Z := by
  rw [mul_right_comm _ Z]
  refine mul_le_mul_of_nonneg_right ((mul_le_mul hy
    (pow_le_pow_left₀ ht hu _) (by positivity) (Real.exp_pos _).le).trans ?_) hZ
  rw [←Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
  exact hk

end Board
end Gauge
end Critical.Shield.Method.Vary
