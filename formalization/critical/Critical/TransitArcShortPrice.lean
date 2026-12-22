import Critical.TransitArcReplayLift
import Critical.TransitArcShortCell

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcShortPriceInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem short_price (hd : 0 < δ) (hz : 0 ≤ Z) (ha : 512 ≤ A) (hh : 1/δ ≤ A) (he : Z ≤ A) :
    Meter.ShortPrice δ (A^2) Z (A^8) := by
  have hp : 1 ≤ A := le_trans (by norm_num) ha
  have hp' := zero_lt_one.trans_le hp
  have h₁ : A ≤ A^3 := by simpa only [pow_one] using
    (pow_le_pow_right₀ hp (by decide : 1 ≤ (3:ℕ)))
  have h₂ : A^2/δ ≤ A^3 := by
    refine le_trans (b := A^2*A) ?_ (pow_succ A 2).symm.le
    rw [← mul_one_div]
    exact mul_le_mul_of_nonneg_left hh (sq_nonneg _)
  have hc : Meter.responsePrice δ (A^2) ≤ 289*A^4 := by
    unfold Meter.responsePrice
    refine (mul_le_mul hh (show 16*(1+A^2/δ)+A^2/δ+256*(1/δ) ≤ 289*A^3 by
      linarith only [h₂,hh.trans h₁,one_le_pow₀ (n:=3) hp]) (by positivity)
      hp'.le).trans_eq (by ring)
  have hb : 290*A^6 ≤ A^8 := by
    refine le_trans (b := A*A^6) (mul_le_mul_of_nonneg_right
      (le_trans (by norm_num) ha) (by positivity)) ?_
    rw [← pow_succ']
    exact pow_le_pow_right₀ hp (by decide)
  refine ⟨?_,?_,?_⟩
  · exact (mul_le_mul (by norm_num : (4:ℝ) ≤ 290) (pow_le_pow_right₀ hp (by decide : 2 ≤ (6:ℕ)))
      (sq_nonneg _) (by norm_num)).trans hb
  · have hu := mul_le_mul (pow_le_pow_left₀ hz he 2) hh (by positivity) (sq_nonneg _)
    linarith only [hu,one_le_pow₀ (n:=6) hp,pow_le_pow_right₀ hp (by decide : 3 ≤ (6:ℕ)),hb]
  have hu := mul_le_mul (pow_le_pow_left₀ hz he 2) hc
    (by unfold Meter.responsePrice; positivity) (sq_nonneg _)
  linarith only [hu,one_le_pow₀ (n:=6) hp,hb]

def shortFund (β N : ℝ) := Real.exp (β/2000*N)

theorem short_payment (hβ : 0 < β) (hn : 0 < N) (ha : 512 ≤ shortFund β N) :
    (64*shortFund β N^8)^2 ≤ shiftMoment β N ∧
    (12*(shortFund β N^8)^3)^4 ≤ Real.exp (β/4*N) := by
  have hp : 0 < shortFund β N := Real.exp_pos _
  constructor
  · refine (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (le_trans (by norm_num : (64:ℝ) ≤ 512) ha)
        (pow_nonneg hp.le 8)) 2).trans ?_
    rw [← pow_succ',← pow_mul,shortFund,shiftMoment,← Real.exp_nat_mul,Real.exp_le_exp]
    norm_num
    linarith only [mul_pos hβ hn]
  refine (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right (le_trans (by norm_num : (12:ℝ) ≤ 512) ha)
      (pow_nonneg (pow_nonneg hp.le 8) 3)) 4).trans ?_
  rw [← pow_mul,← pow_succ',← pow_mul,shortFund,← Real.exp_nat_mul,Real.exp_le_exp]
  norm_num
  linarith only [mul_pos hβ hn]

end Gauge
end Critical.Shield.Method.Vary
