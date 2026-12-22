import Critical.TransitArcShortRange

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcShortBudgetInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 270000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}


open Trajectory.Body.Link LinearFlow LinearFlow.GridLine Secant Coordinates
variable {A R l r κ C T D₀ δ θ ξ M₀ : ℝ} {p z p' z' : Record.Box}
  {v : Gauge W φ m B (scale j)} {v' : Gauge W φ m.half B (scale (j+1))}
  {c : ℝ → ℝ} {k i : ℕ}

variable {b : ℝ → State} {a L : Coordinates.Kinetic} {Hs σ : ℝ}
  {pulse₀ : (ℕ → Ω) → UnitTorusOperator}

local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "η₀" => constantMode (Seed.copy W 0)

variable {y : ℝ}


open Meter.Trace.Growth



open scoped ContinuousMap


open Meter.Drop
variable {E X : ℝ} {g : Gauge W φ m B M}
variable {Z θ₁ : ℝ} {d : GridDrop.Rates β C Z θ₁}

structure ShortBudget (q : Plan β) (B J Z M : ℝ) : Prop where
  large : 512 ≤ shortFund β M
  base : B*Real.sqrt M*J+J ≤ shortFund β M
  potential : 2*(q.setup.potential+1) ≤ shortFund β M
  price : Meter.ShortPrice (β/2) (shortFund β M^2) (Z*M) (shortFund β M^8)

theorem short_linear (hβ : 0 < β) (A : ℝ) :
    ∀ᶠ M in atTop, A*M ≤ shortFund β M := by
  have he := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1:ℝ) (β/2000)
    (by positivity)).const_mul A
  rw [mul_zero] at he
  filter_upwards [he.eventually (ge_mem_nhds zero_lt_one)] with M h
  rw [Real.rpow_one,← mul_assoc,neg_mul,Real.exp_neg,← div_eq_mul_inv,
    div_le_one (Real.exp_pos _)] at h
  exact h

theorem short_budgets (q : Plan β) (B : ℝ) (hj : 0 ≤ J) (hz : 0 < Z) :
    ∀ᶠ M in atTop, ShortBudget q B J Z M := by
  have hb := q.beta
  have he := Real.tendsto_exp_atTop.comp
    ((tendsto_id : Tendsto (fun u : ℝ => u) atTop atTop).const_mul_atTop
      (show 0 < β/2000 by positivity))
  filter_upwards [eventually_ge_atTop (1:ℝ),short_linear hb (|B| * J+J),short_linear hb Z,
    he.eventually (eventually_ge_atTop 512),he.eventually (eventually_ge_atTop (1/(β/2))),
    he.eventually (eventually_ge_atTop (2*(q.setup.potential+1)))] with M hM h₀ h₁ h₂ h₃ h₄
  have hm := zero_lt_one.trans_le hM
  refine ⟨h₂,?_,h₄,short_price (half_pos hb) (mul_pos hz hm).le h₂ h₃ h₁⟩
  refine le_trans ?_ h₀
  rw [add_mul,mul_right_comm |B|]
  have hs : Real.sqrt M ≤ M := Real.sqrt_le_iff.mpr ⟨hm.le,by nlinarith only [hM]⟩
  exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul (le_abs_self B) hs
    (Real.sqrt_nonneg _) (abs_nonneg _)) hj) (le_mul_of_one_le_right hj hM)

end Gauge
end Critical.Shield.Method.Vary
