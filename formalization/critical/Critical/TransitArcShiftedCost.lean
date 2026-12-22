import Critical.TransitArcDropOutput
import Critical.TransitArcDropLimit

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcShiftPriceInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 210000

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



variable {Z θ₁ : ℝ} {d : GridDrop.Rates β C Z θ₁}

open Meter.Drop


def shiftMoment (β N : ℝ) := Real.exp (β/32*N)

theorem shift_price_window (d : GridDrop.Rates β C Z θ₁) :
    ∀ᶠ N in atTop, regionalCost (shiftMoment β N)
      (Real.exp (C*N)*Real.exp (-(θ₁/16)*(Z*N))) (Real.exp (C*N)) (Z*N) (θ₁/16)
        ≤ (GridDrop.envelope β N)^2 := by
  let L := 2*(2*Z+1)^4+4*packing (θ₁/16)
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(4:ℕ) : ℝ) (β/32)
    (div_pos d.positive (by norm_num))).const_mul L
  rw [mul_zero] at ht
  have hh : ∀ᶠ N : ℝ in atTop, L*(N^4*Real.exp (-(β/32*N))) ≤ 1 := by
    simpa only [Real.rpow_natCast,neg_mul] using ht.eventually (ge_mem_nhds zero_lt_one)
  filter_upwards [hh,eventually_ge_atTop (1:ℝ)] with N h hN
  have hn := zero_le_one.trans hN
  have hz := d.sep
  have hb := d.positive
  have he : Real.exp (C*N)*(Real.exp (C*N)*Real.exp (-(θ₁/16)*(Z*N))) ≤
      Real.exp (β/32*N)*N^4 := by
    refine le_trans ?_ (le_mul_of_one_le_right (Real.exp_pos _).le (one_le_pow₀ hN))
    rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right d.spare hn,mul_nonneg hb.le hn]
  have hw := pow_le_pow_left₀ (by positivity)
    (show 2*(Z*N)+1 ≤ (2*Z+1)*N by linarith only [hN]) 4
  rw [mul_pow] at hw
  have h₁ := mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 2*Real.exp (β/32*N))
  have h₂ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 4)) (packing_nonneg (θ₁/16))
  rw [Real.exp_neg,← mul_assoc,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),one_mul] at h
  have h₃ := mul_le_mul_of_nonneg_right h (Real.exp_pos (β/32*N)).le
  unfold regionalCost shiftMoment GridDrop.envelope
  linarith only [h₁,h₂,show (2*(2*Z+1)^4+4*packing (θ₁/16))*N^4*Real.exp (β/32*N) ≤
    Real.exp (β/32*N)*Real.exp (β/32*N) from h₃]

end Gauge
end Critical.Shield.Method.Vary
