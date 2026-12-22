import Critical.StripReadingCost
import Critical.TransitArcTrace

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance transitArcBudgetInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
local notation "State" => Trajectory.Body

open Trajectory (Rules Chart)

namespace Batch
variable {α B J : ℝ} {d : LocalPlan (α/2)} {s : Seed.Plan d.s.β} {m : Method s.setup}
  {r : Rules} {k : ℕ} {b : MassBox φ}
  (p : Batch W φ m B r k) (f : ∀ i, Option (Launch W i b)) (A : ℝ)
  (z : Transit) {i : Cutoff} {j : ℕ} {x : ℝ}

open Trajectory.Chart MeanPath
variable {u : ℝ}
open Trajectory.Body.Link


open LinearFlow Gauge

variable {R T K δ κ L ξ D U : ℝ}

open Trajectory (StripChain)
variable {γ : ℝ} {q : Plan γ} {e : Method q.setup}
  {F : ℝ → State → Fast} {M N H V : ℝ}

def localPrice (κ N : ℝ) := Real.exp (-(200*κ)*N)

theorem local_budget (hκ : 0 < κ) (K : ℝ) :
    ∀ᶠ N in atTop, ∀ {L M : ℝ} {k : ℕ}, N/2 ≤ M → M ≤ L → L ≤ 4*N → (k:ℝ) ≤ K*M^5 →
      (-M - -L)*localPrice κ N + k*(2*localPrice κ N) ≤ allowance κ N := by
  let B := 4 + 2*|K| *4^5
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(5:ℕ))
    (8*κ) (by positivity)).const_mul B
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (ge_mem_nhds (show (0:ℝ) < 1/8 by norm_num)),
    eventually_ge_atTop (1:ℝ)] with N hN hn L M k hm hl hu hk
  rw [Real.rpow_natCast] at hN
  have hp : 0 < N := zero_lt_one.trans_le hn
  have hM : 0 < M := lt_of_lt_of_le (by positivity) hm
  have hn' : N ≤ N^5 := le_self_pow₀ hn (by norm_num)
  have hc : (k:ℝ) ≤ |K| * (4*N)^5 := by
    refine hk.trans ((mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)).trans ?_)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM.le (hl.trans hu) 5) (abs_nonneg _)
  have hb : -M - -L + 2*k ≤ B*N^5 := by
    unfold B
    linarith only [hc,hM,hu,hn']
  rw [show (-M - -L)*localPrice κ N + k*(2*localPrice κ N) =
    (-M - -L + 2*k)*localPrice κ N by ring]
  refine (mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le).trans ?_
  unfold allowance
  rw [show -(200*κ)*N = -(8*κ)*N + -(8*(24*κ))*N by ring,Real.exp_add]
  have hh := mul_le_mul_of_nonneg_right hN (Real.exp_pos (-(8*(24*κ))*N)).le
  linarith only [hh]

end Batch
end Critical.Shield.Method.Vary
