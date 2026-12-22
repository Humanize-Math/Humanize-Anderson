import Critical.SpatialRestartResponse
import Critical.ResetRates

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialRestartPricesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




local instance spatialRestartPricesSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialRestartPricesBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}





variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)

local notation "T₀" => (2*(|M*Real.log N|+1))^4

/-- The factor from the local cube, the size of the schedule and both
energy charges fit inside an arbitrarily small positive exponent. -/
theorem local_price (q : Plan β) (hγ : 0 < γ) :
    ∀ᶠ A in atTop, ∀ {l : ℕ} {T : ℝ}, 0 ≤ T → T ≤ A^12 → (l:ℝ) ≤ q.setup.loss.K*A →
      T * (4*responsePrice q l (Real.exp (γ*A)) (Real.exp (γ*A))) ≤ Real.exp (4*γ*A) := by
  let c := (probeConstant/β)*q.setup.M
  have hc : 0 ≤ c := mul_nonneg (div_nonneg probeConstant_nonneg q.beta.le) q.setup.nonneg
  let b := 4*(8+q.setup.loss.K*c)
  filter_upwards [eventually_ge_atTop (1:ℝ),Reset.eventually_poly hγ 13 b] with A ha hb
  intro l T hT hh hl
  have ha₀ : 0 < A := lt_of_lt_of_le zero_lt_one ha
  let E := Real.exp (γ*A)
  have he : 1 ≤ E := Real.one_le_exp_iff.mpr (mul_nonneg hγ.le ha₀.le)
  have he' : 0 < E := Real.exp_pos _
  have hx : responsePrice q l E E ≤ (8+q.setup.loss.K*c)*A*E^2 := by
    calc
      _ = 8*E + l*c*E^2 := by unfold responsePrice c; ring
      _ ≤ 8*A*E^2 + q.setup.loss.K*A*c*E^2 := by
        refine add_le_add ?_ (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hl hc) (sq_nonneg _))
        rw [mul_assoc (8:ℝ)]
        exact mul_le_mul_of_nonneg_left ((le_self_pow₀ he (by decide : 2 ≠ 0)).trans
          (le_mul_of_one_le_left (show 0 ≤ E^2 by positivity) ha)) (by norm_num)
      _ = _ := by ring
  have hk := q.setup.loss.pos
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx (by norm_num : (0:ℝ) ≤ 4)) hT).trans ?_
  refine (mul_le_mul_of_nonneg_right hh (by positivity)).trans ?_
  calc
    _ = b*A^13*E^2 := by unfold b; ring
    _ ≤ E*E^2 := mul_le_mul_of_nonneg_right hb (sq_nonneg _)
    _ = Real.exp (3*γ*A) := by
      unfold E
      rw [sq,← Real.exp_add,← Real.exp_add]
      congr 1; ring
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith only [mul_pos hγ ha₀])

/-- An exponential bound at the microscopic end is absorbed by the
cubic separation of the spatial cut. -/
theorem remote_price (C u : ℝ) (hκ : 0 < κ) :
    ∀ᶠ A in atTop, ∀ {T : ℝ}, T ≤ A^12 →
      T*8*C^2 * Real.exp (u*A + -(κ*A^3/336)) ≤ Real.exp (-42*A) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (336*(u+43)/κ),
    Reset.eventually_poly zero_lt_one 12 (8*C^2)] with A ha hu he
  intro T ht
  have ha₀ := zero_lt_one.trans_le ha
  have hs : (u+43)*A ≤ κ*A^3/336 := by
    have hh := mul_le_mul_of_nonneg_right ((div_le_iff₀ hκ).mp hu) ha₀.le
    have hx := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ ha (show 2 ≤ 3 by decide)) hκ.le
    linarith only [hh,hx]
  have hb : T*8*C^2 ≤ Real.exp (1*A) := by
    rw [mul_assoc,mul_comm]
    exact (mul_le_mul_of_nonneg_left ht (by positivity)).trans he
  refine (mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [hs]

theorem cube_price (M : ℝ) :
    ∀ᶠ A in atTop, ∀ {N θ}, Fit N A θ → 224*(|M*Real.log N|+1) ≤ A^3 ∧
      (2*(|M*Real.log N|+1))^4 ≤ A^12 ∧ A^3*Real.exp (-A/100) ≤ 1 := by
  filter_upwards [eventually_ge_atTop (448:ℝ), eventually_ge_atTop |M|,
      Reset.eventually_poly (show (0:ℝ)<1/100 by norm_num) 3 1] with A ha hm he
  intro N θ h
  have h₁ : 1 ≤ A := h.positive.le.trans h.low
  have hl := (Real.log_le_sub_one_of_pos (zero_lt_one.trans h.positive)).trans
    ((sub_le_self _ zero_le_one).trans h.low)
  have hf : 224*(|M*Real.log N|+1) ≤ A^3 := by
    rw [abs_mul,abs_of_pos (Real.log_pos h.positive)]
    have hb := mul_le_mul hm hl (Real.log_pos h.positive).le (zero_le_one.trans h₁)
    have hc := mul_le_mul_of_nonneg_right ha (sq_nonneg A)
    linarith only [hb,hc,one_le_pow₀ h₁ (n:=2)]
  refine ⟨hf,?_,?_⟩
  · rw [show (12:ℕ) = 3*4 by decide,pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith only [hf,abs_nonneg (M*Real.log N)]) 4
  rw [show -A/100 = -(1/100*A) by ring,Real.exp_neg,←div_eq_mul_inv,div_le_one (Real.exp_pos _)]
  simpa only [one_mul] using he

end Board
end Gauge
end Critical.Shield.Method.Vary
