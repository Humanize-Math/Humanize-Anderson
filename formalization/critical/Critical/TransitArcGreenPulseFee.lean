import Critical.TransitArcGreenLoose
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcGreenFeeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance arcGreenFeeSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance arcGreenFeeBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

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


theorem pulse_point_price (L u : ℝ) (hγ : 0 < γ) :
    ∀ᶠ A in atTop, ∀ {U : ℝ}, 0 ≤ U → U ≤ Real.exp (u*A) →
      3*L^2*Real.exp (-(γ*A^2))*U ≤ Real.exp (-42*A) ∧
      L^2*U ≤ Real.exp ((u+5)*A) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop ((u+43)/γ),
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (3*L^2))] with A ha hu he
  intro U hu₀ hU
  have hh := mul_le_mul_of_nonneg_right ((div_le_iff₀ hγ).mp hu)
    (zero_le_one.trans ha)
  constructor
  · have hb := mul_le_mul_of_nonneg_right he (Real.exp_pos (-(γ*A^2))).le
    refine (mul_le_mul hb hU hu₀ (by positivity)).trans ?_
    rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    linarith only [hh]
  · have hb : L^2 ≤ Real.exp A := by linarith only [he,sq_nonneg L]
    refine (mul_le_mul hb hU hu₀ (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith only [ha]

theorem point_fee {T σ B H U Y F δ Z : ℝ} {e D : ℕ}
    (ht : 0 < T) (ht₁ : T ≤ 1) (hl : 0 ≤ L)
    (hs : 0 ≤ σ) (hb : 0 ≤ B) (hh : 0 ≤ H) (hu : 0 ≤ U)
    (hf : 0 ≤ F) (hd : δ ≤ 1) (ha : 2 ≤ A) (he : e+1 ≤ D)
    (hv : Y ≤ σ*(U*B)) (hc : T^3*Z ≤ A^e) (hr : 3*L^2*F*U ≤ δ) :
    T^3*(Z*(σ*H)+3*(L/T)*((L/T)*F)*(Y+U*(σ*H))) ≤ σ*(δ*B+A^D*H) := by
  have h₁ : 1 ≤ A := by linarith
  have hp := one_le_pow₀ h₁ (n:=e)
  have he' : A^e+δ ≤ A^D := by
    refine le_trans ?_ (pow_le_pow_right₀ h₁ he)
    rw [pow_succ]
    linarith only [hd,hp,mul_le_mul_of_nonneg_left ha (zero_le_one.trans hp)]
  have hs' : T*(3*L^2*F*U) ≤ δ :=
    (mul_le_of_le_one_left (by positivity) ht₁).trans hr
  calc
    _ ≤ T^3*(Z*(σ*H)+3*(L/T)*((L/T)*F)*(σ*(U*B)+U*(σ*H))) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (add_le_add hv le_rfl) (by positivity))) (by positivity)
    _ = (T^3*Z)*(σ*H) + T*(3*L^2*F*U)*(σ*(B+H)) := by field_simp; ring
    _ ≤ A^e*(σ*H) + δ*(σ*(B+H)) :=
      add_le_add (mul_le_mul_of_nonneg_right hc (by positivity))
        (mul_le_mul_of_nonneg_right hs' (by positivity))
    _ = σ*(δ*B+(A^e+δ)*H) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right he' hh)) hs

theorem point_crude_fee {T σ B U Y Z : ℝ} (ht : 0 < T) (ht₁ : T ≤ 1)
    (hs : 0 ≤ σ) (hb : 0 ≤ B) (hu : 0 ≤ U)
    (hv : Y ≤ σ*(U*B)) (hc : L^2*U ≤ Z) :
    T^3*((L/T)^2*Y) ≤ σ*(Z*B) := by
  calc
    _ ≤ T^3*((L/T)^2*(σ*(U*B))) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hv (sq_nonneg _)) (by positivity)
    _ = σ*((T*(L^2*U))*B) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_left (by positivity) ht₁).trans hc) hb) hs

end Board
end Gauge
end Critical.Shield.Method.Vary
