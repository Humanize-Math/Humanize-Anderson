import Critical.TransitArcVisitPrice
import Critical.TransitArcVisitSparse

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance arcVisitCostInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



private theorem rate_bound {v : Input} (hn : 1 ≤ N) (ha : N/3 ≤ A) (ha' : A ≤ 4*N)
    (hu : γ ≤ 1/1000) (hv : ‖kinetic v.2.1‖ ≤ A^2) :
    Shot.Rate v A (Real.exp (-A/9)) (-γ*N) ≤
      18*N^2*Real.exp (-(γ/16)*N) := by
  have hn' := zero_le_one.trans hn
  have ha₀ : 0 ≤ A := by linarith only [ha,hn']
  have ht : Real.exp (-2*A) ≤ Real.exp (-A/9) := Real.exp_le_exp.mpr (by linarith only [ha₀])
  have he : Real.exp (A/32) * (Real.exp (-A/9) + Real.exp (-2*A)) / Real.exp (2*(-γ*N))^3 ≤
      2 * Real.exp (-(γ/16)*N) := by
    refine (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl ht) (Real.exp_pos _).le) (by positivity)).trans ?_
    rw [← two_mul,mul_left_comm, mul_div_assoc,← Real.exp_add,← Real.exp_nat_mul,← Real.exp_sub]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [Real.exp_le_exp]
    push_cast
    linarith only [ha,hn',mul_le_mul_of_nonneg_right hu hn']
  unfold Shot.Rate
  rw [show -γ*N / 16 = -(γ/16)*N by ring]
  refine (add_le_add he le_rfl).trans ?_
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  linarith only [hv,pow_le_pow_left₀ ha₀ ha' 2,one_le_pow₀ (n:=2) hn]

theorem visit_local_budget (C : ℝ) (hu : γ ≤ 1/1000) (hk : 0 < κ)
    (hk' : 400000*κ ≤ γ) :
    ∀ᶠ N in atTop, ∀ {A : ℝ}, N/3 ≤ A → A ≤ 4*N →
      ∀ {v : Input}, ‖kinetic v.2.1‖ ≤ A^2 →
      195^2*C^2*(A^27*Shot.Rate v A (Real.exp (-A/9)) (-γ*N)) + Real.exp (-A) ≤
        signedPrice κ N := by
  let c := (195:ℝ)^2*C^2*4^27*18
  have hc : 0 ≤ c := by unfold c; positivity
  have hp : 0 < γ/16-202*κ := by linarith only [hk,hk']
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(29:ℕ)) _ hp).const_mul (c+1)
  simp only [Real.rpow_natCast,mul_zero] at ht
  filter_upwards [ht.eventually (ge_mem_nhds zero_lt_one),
    eventually_ge_atTop (1:ℝ)] with N hm hn A ha ha' v hv
  have hn' := zero_le_one.trans hn
  have h₀ : 0 ≤ A := by linarith only [ha,hn']
  have he : Real.exp (-A) ≤ N^29*Real.exp (-(γ/16)*N) := by
    refine le_trans (Real.exp_le_exp.mpr ?_)
      (le_mul_of_one_le_left (Real.exp_pos _).le (one_le_pow₀ hn))
    linarith only [ha,hn',mul_le_mul_of_nonneg_right hu hn']
  calc
    _ ≤ 195^2*C^2*((4*N)^27*(18*N^2*Real.exp (-(γ/16)*N))) + N^29*Real.exp (-(γ/16)*N) := by
      exact add_le_add (mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left (rate_bound hn ha ha' hu hv) (pow_nonneg h₀ _)).trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h₀ ha' _) (by positivity))) (by positivity)) he
    _ = (c+1)*(N^29*Real.exp (-(γ/16-202*κ)*N))*signedPrice κ N := by
      rw [signedPrice,mul_assoc (c+1),mul_assoc (N^29),← Real.exp_add,
        show -(γ/16-202*κ)*N+-(202*κ)*N= -(γ/16)*N by ring]
      unfold c
      ring
    _ ≤ _ := mul_le_of_le_one_left (Real.exp_pos _).le hm

end Batch
end Critical.Shield.Method.Vary
