import Critical.TransitArcJetPair

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body Collar
open scoped FixedMass NNReal InnerProductSpace ComplexConjugate ContDiff
local instance arcKineticGeoInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000
local notation "State" => Trajectory.Body
local notation "H" => UnitTorusL2
local notation "D₀" => UnitTorusDomain

namespace Gauge
namespace JetCut

variable {A r β y : ℝ}

def GateScale (A r : ℝ) :=
  ∀ x : UnitTorus, ∃ B : ℝ, ∃ d : Rings.Gate x (2*(A^2/512*r)) B, d.k ≤ Real.exp A^22

structure Geometry (A r : ℝ) : Prop where
  positive : 0 < r
  circle : 2*Real.pi*r ≤ 1
  radius : r ≤ A^2/512*r
  gate : GateScale A r

theorem geometry (hb : 0 < β) :
    ∀ᶠ A in atTop, ∀ {y : ℝ}, y ≤ -β*A → (radiusTime y)⁻¹ ≤ Real.exp A^6 →
      Geometry A (Real.sqrt (radiusTime y)) := by
  obtain ⟨B,hB,h⟩ := Rings.gates
  have he := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(2:ℕ):ℝ) β hb
  filter_upwards [he.eventually (ge_mem_nhds zero_lt_one),
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop B),
    eventually_ge_atTop (32:ℝ)] with A ht hc ha y hy hs
  change A^((2:ℕ):ℝ)*Real.exp (-β*A) ≤ 1 at ht
  rw [Real.rpow_natCast] at ht
  let r := Real.sqrt (radiusTime y)
  have hr : 0 < r := Real.sqrt_pos.mpr (Alarm.Mass.pos _)
  have h₀ : 512 ≤ A^2 := by nlinarith only [ha]
  have h₁ : A^2*r ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) ht
    unfold r radiusTime
    rw [Real.sqrt_sq (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr hy
  have h₂ : 2*Real.pi*r ≤ 1 :=
    (mul_le_mul_of_nonneg_right (by linarith only [Real.pi_le_four,h₀] : 2*Real.pi ≤ A^2)
      hr.le).trans h₁
  have h₃ : r ≤ A^2/512*r :=
    le_mul_of_one_le_left hr.le (by linarith only [h₀])
  refine ⟨hr,h₂,h₃,fun x => ?_⟩
  obtain ⟨d⟩ := h x (show 0 < 2*(A^2/512*r) by positivity) (by linarith only [h₁])
  refine ⟨B,d,?_⟩
  have hu : r ≤ 1 := by linarith only [h₁,mul_le_mul_of_nonneg_right h₀ hr.le,hr]
  have hh : r⁻¹ ≤ Real.exp A^6 := by
    refine (le_self_pow₀ ((one_le_inv₀ hr).mpr hu) (by decide : (2:ℕ) ≠ 0)).trans ?_
    unfold r
    rw [inv_pow,Real.sq_sqrt (Alarm.Mass.pos _).le]
    exact hs
  have hk : d.k*r ≤ Real.exp A :=
    (mul_le_mul_of_nonneg_left (show r ≤ 2*(A^2/512*r) by linarith only [hr,h₃]) d.pos).trans
      (d.scale.trans hc)
  have hp : 1 ≤ Real.exp A := by linarith only [Real.add_one_le_exp A,ha]
  calc
    d.k = (d.k*r)*r⁻¹ := by field_simp
    _ ≤ Real.exp A*Real.exp A^6 := mul_le_mul hk hh (by positivity) (Real.exp_pos _).le
    _ = Real.exp A^7 := by ring
    _ ≤ _ := pow_le_pow_right₀ hp (by decide)

end JetCut
end Gauge
end Critical.Shield.Method.Vary
