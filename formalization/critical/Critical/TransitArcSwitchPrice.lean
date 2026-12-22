import Critical.TransitArcAbsolute
import Critical.TransitArcStripRange

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance arcEarlyCostFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
local notation "State" => Trajectory.Body

open Trajectory (Rules Chart)

namespace Batch
variable {α B J : ℝ} {d : LocalPlan (α/2)} {s : Seed.Plan d.s.β} {m : Method s.setup}
  {r : Rules} {j : ℕ} {A A' : ℝ}

open Trajectory.Chart MeanPath
variable {u : ℝ}
open Trajectory.Body.Link


open LinearFlow Gauge

variable {R T K δ κ L ξ D U : ℝ}

open Trajectory (StripChain)
variable {γ : ℝ} {q : Plan γ} {e : Method q.setup}
  {F : ℝ → State → Fast} {M N H V : ℝ}

open Trajectory (Slot StripField activeStrip NearLip Ray direction)
local notation "Input" => ℝ × State × State


local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Modes4" => Grid 4 → (ℕ → Ω) → ℝ
variable {n : ℕ} {w : Input} {a b : ℝ} {C E : ℝ}

variable {γ₁ : ℝ} {q₁ : Plan γ₁} {e₁ : Method q₁.setup}
variable {h : StripRange W φ m B J γ N}


def switchFee (γ M : ℝ) := 2*Real.exp (-((γ/2)*M)/60)

theorem switch_price (hk : 0 < κ) (hg : 400000*κ ≤ γ) :
    ∀ᶠ N in atTop, ∀ {M : ℝ}, N/2 ≤ M →
      Meter.AbsoluteCost N ((4*N)^108) (switchFee γ M) (modePrice κ N/3) := by
  filter_upwards [Reset.eventually_poly (show 0 < 203*κ by positivity) 109 (3*(8+4^108)),
    Reset.eventually_poly (show 0 < κ from hk) 0 24,eventually_ge_atTop (1:ℝ)]
    with N hC he h₁ M hm
  have hn := zero_lt_one.trans_le h₁
  have hc : 3*(8+(4*N)^108)*N ≤ Real.exp (203*κ*N) := by
    apply le_trans _ hC
    rw [mul_pow,show (109:ℕ) = 108+1 by decide,pow_succ N 108,← mul_assoc _ (N^108) N]
    apply mul_le_mul_of_nonneg_right _ hn.le
    rw [mul_assoc,add_mul]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact add_le_add (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ h₁)) le_rfl
  rw [pow_zero,mul_one] at he
  have hp : 0 < γ := by linarith only [hk,hg]
  have hd : 606*κ*N ≤ (γ/2)*M/60 := by
    linarith only [mul_le_mul_of_nonneg_right hg hn.le,
      mul_le_mul_of_nonneg_left hm hp.le,mul_pos hk hn]
  unfold switchFee modePrice
  refine ⟨hn,?_,Real.exp (202*κ*N),Real.exp_pos _,?_⟩
  · rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4),le_div_iff₀ (by norm_num : (0:ℝ) < 3)]
    have hi := mul_le_mul_of_nonneg_right he (Real.exp_pos (-((γ/2)*M)/60)).le
    rw [← Real.exp_add] at hi
    have hu := Real.exp_le_exp.mpr
      (show κ*N + -((γ/2)*M)/60 ≤ -(201*κ)*N by linarith only [hd,mul_pos hk hn])
    linarith only [hi,hu]
  have ht : Real.exp (202*κ*N)^3 * Real.exp (-((γ/2)*M)/60) ≤ 1 := by
    rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_one_iff]
    push_cast
    linarith only [hd]
  rw [show Real.exp (202*κ*N)^2*(Real.exp (-(201*κ)*N)/3) =
      Real.exp (203*κ*N)/3 by
    rw [← mul_div_assoc,← Real.exp_nat_mul,← Real.exp_add]
    push_cast
    rw [show 2*(202*κ*N) + -(201*κ)*N = 203*κ*N by ring] ]
  refine (mul_le_mul_of_nonneg_left (show 2*Real.exp (202*κ*N)^3*
    (2*Real.exp (-((γ/2)*M)/60)+2*Real.exp (-((γ/2)*M)/60))+(4*N)^108 ≤ 8+(4*N)^108 by
      linarith only [ht]) hn.le).trans ?_
  linarith only [hc]

end Batch
end Critical.Shield.Method.Vary
