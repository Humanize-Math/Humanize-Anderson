import Critical.TransitArcStripRange

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance stripLossFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


def signedPrice (κ N : ℝ) := Real.exp (-(202*κ)*N)

theorem signed_budget (hk : 0 < κ) (hk' : 606*κ ≤ 1) :
    ∀ᶠ N in atTop, ∀ {A : ℝ}, N/3 ≤ A →
      4*Real.exp (-A) + signedPrice κ N ≤ modePrice κ N/(4*N) := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(1:ℕ)) κ hk).const_mul 20
  simp only [Real.rpow_natCast,pow_one,mul_zero] at ht
  filter_upwards [ht.eventually (ge_mem_nhds zero_lt_one),
    eventually_gt_atTop (0:ℝ)] with N he hn A ha
  have h₀ : Real.exp (-A) ≤ signedPrice κ N :=
    Real.exp_le_exp.mpr (by linarith only [ha,mul_le_mul_of_nonneg_right hk' hn.le])
  refine (le_div_iff₀ (by positivity : 0 < 4*N)).mpr
    ((mul_le_mul_of_nonneg_right (show 4*Real.exp (-A)+signedPrice κ N ≤
      5*signedPrice κ N by linarith only [h₀]) (by positivity)).trans ?_)
  unfold signedPrice modePrice
  rw [show -(202*κ)*N = -κ*N + -(201*κ)*N by ring,Real.exp_add]
  exact (show 5*(Real.exp (-κ*N)*Real.exp (-(201*κ)*N))*(4*N) =
      20*(N*Real.exp (-κ*N))*Real.exp (-(201*κ)*N) by ring).trans_le
    ((mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans_eq (one_mul _))

theorem strip_time (hg : 0 < γ) (hs : 0 < V) :
    ∀ᶠ N in atTop, RealAxis.HeatSymbol.time (-(-γ*N)) ≤ V := by
  filter_upwards [eventually_ge_atTop ((-Real.log V)/(2*γ))] with N hn
  rw [RealAxis.HeatSymbol.time,neg_neg,← Real.exp_nat_mul,← Real.le_log_iff_exp_le hs]
  push_cast
  linarith only [(div_le_iff₀ (by positivity : 0 < 2*γ)).mp hn]

end Batch
end Critical.Shield.Method.Vary
