import Critical.TransitArcRawSpeed
import Critical.TransitArcRawCut
import Critical.TransitArcSideBase
import Critical.TransitLevelFree

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcRawPriceInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {n : ℕ} {Y F : ℝ → Modes.Sample (ℕ → Ω)}


theorem ReplayWindow.raw_price_bound (v : g.ReplayWindow J d)
    (hc : 32*(historyExponent m+512) ≤ crudePrice m)
    {S : Set (ℕ → Ω)} (hs : (law₀).real Sᶜ ≤ Real.exp (-(crudePrice m+2)*M)) :
    (law₀).real Sᶜ*v.X^32 ≤ 1 := by
  refine (mul_le_mul_of_nonneg_right hs (by positivity)).trans ?_
  rw [v.formula,← Real.exp_nat_mul,← Real.exp_add,← Real.exp_nat_mul,← Real.exp_add,
    Real.exp_le_one_iff]
  norm_num
  linarith only [mul_le_mul_of_nonneg_right hc g.pos.le,g.pos]

theorem raw_fund (ha : 512 ≤ shortFund β M) : 2 ≤ shortFund β M^4 :=
  le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 512) ha 4)

theorem raw_fund_sq (β M : ℝ) : (shortFund β M^4)^2 = shortFund β M^8 := by
  rw [← pow_mul]

variable {Q Q' : (ℕ → Ω) → UnitTorusOperator}

def RawPairOn (g : Gauge W φ m B M) (n : ℕ) (Y : Modes.Sample (ℕ → Ω))
    (a : Coordinates.Kinetic) (Q Q' : (ℕ → Ω) → UnitTorusOperator) (σ : ℝ)
    (S : Set (ℕ → Ω)) : Prop :=
  let t := g.grid.t (n+1)
  RawOn (g.grid.tiles n) law₀ S (Meter.changeScreen Y (g.grid.t n) t a Q) σ (shortFund β M^4) ∧
  RawOn (g.grid.tiles n) law₀ S Q' σ (shortFund β M^4)

end Gauge
end Critical.Shield.Method.Vary
