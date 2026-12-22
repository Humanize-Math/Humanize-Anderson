import Critical.TransitArcVisitRates
import Critical.TransitArcVisitCost

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance arcVisitReserveInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 690000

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


variable {a₀ : State} {c : ℝ}



theorem visit_reserve (C : ℝ) (hu : γ ≤ 1/1000) (hk : 0 < κ)
    (hk' : 400000*κ ≤ γ) :
    ∀ᶠ N in atTop, ∀ {A L : ℝ}, N/3 ≤ A → A ≤ 4*N → N/3 ≤ L →
      ∀ {v : Input}, ‖kinetic v.2.1‖ ≤ A^2 →
      195^2*C^2*(A^27*Shot.Rate v A (Real.exp (-A/9)) (-γ*N)) + Real.exp (-A) +
        9*Real.exp (-(L/2)) ≤ signedPrice κ N := by
  filter_upwards [visit_local_budget (2*C) hu hk hk',eventually_ge_atTop (200:ℝ)]
    with N hh hn A L ha ha' hl v hv
  have hn' : 0 ≤ N := by linarith only [hn]
  have h₀ : Real.exp (-A) ≤ Real.exp (-(N/6)) := Real.exp_le_exp.mpr (by linarith only [ha,hn'])
  have h₁ : Real.exp (-(L/2)) ≤ Real.exp (-(N/6)) := Real.exp_le_exp.mpr (by linarith only [hl])
  have h₂ : (20:ℝ) ≤ Real.exp (-(202*κ)*N - -(N/6)) := by
    have hc : 202*κ ≤ 1/100 := by linarith only [hk',hu]
    linarith only [Real.add_one_le_exp (-(202*κ)*N - -(N/6)),hn,
      mul_le_mul_of_nonneg_right hc hn']
  have h₃ : 20 * Real.exp (-(N/6)) ≤ signedPrice κ N := by
    rw [← le_div_iff₀ (Real.exp_pos _),signedPrice,← Real.exp_sub]
    exact h₂
  linarith only [h₀,h₁,h₃,Real.exp_pos (-(N/6)),hh ha ha' (v:=v) hv]


end Batch
end Critical.Shield.Method.Vary
