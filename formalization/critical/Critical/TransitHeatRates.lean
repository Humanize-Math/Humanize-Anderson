import Critical.TransitHeatBudget

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitHeatRatesInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


open Shot Shot.Backheat

private theorem floor_margin {r t u α : ℝ} (ht : 0 < t) (hu : 0 < u) (htu : u ≤ t)
    (hs : 2 ≤ r) (ha : α*A^2 ≤ r) :
    α/2*A^2 ≤ (4*(r*Real.sqrt t))^2/(32*(u/16)) := by
  rw [le_div_iff₀ (by positivity),mul_pow,mul_pow,Real.sq_sqrt ht.le]
  have hr : r ≤ r^2 := by nlinarith only [hs]
  have hh := mul_le_mul_of_nonneg_right (ha.trans hr) hu.le
  have he := mul_le_mul_of_nonneg_left htu (sq_nonneg r)
  linarith only [hh,he,mul_nonneg (sq_nonneg r) ht.le]

/-- At the same earlier heat time tᵢ/16 as the measured block, choose a single
degree working for every later time and every observation center. -/
theorem recovery_order (d : ℕ) {α η : ℝ} (hα : 0 < α) (hη : 0 ≤ η) :
    ∀ᶠ A : ℝ in atTop, ∃ l : ℕ, 0 < l ∧
      ∀ {r t u M E J : ℝ}, 0 < t → 0 < u → u ≤ t → 2 ≤ r → α*A^2 ≤ r →
      M ≤ (A^(d+2))^3 → E ≤ (A^(d+2))^3*Real.exp (-(α*A)*A) →
      J ≤ (A^(d+2))^3*Real.exp (-(α*A)*A) →
      Backheat.total (u/16) (4*(r*Real.sqrt t)) l M E J ≤ Real.exp (-η*A) := by
  let H := ((d+2:ℕ):ℝ)*3
  have hH : 0 ≤ H := by unfold H; positivity
  filter_upwards [squeeze (half_pos hα) hH hη,eventually_ge_atTop (0:ℝ),
    eventually_ge_atTop (2*H/α)] with A hs hA he
  have hp : (A^(d+2))^3 ≤ Real.exp (H*A) := by
    refine (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ hA
      (show A ≤ Real.exp A by linarith only [Real.add_one_le_exp A]) (d+2)) 3).trans_eq ?_
    rw [← Real.exp_nat_mul,← Real.exp_nat_mul]
    unfold H
    push_cast
    ring_nf
  have hr : (A^(d+2))^3*Real.exp (-(α*A)*A) ≤ Real.exp (-(α/2)*A^2) := by
    refine (mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hα).mp he) hA]
  obtain ⟨l,hl,h⟩ := hs
  refine ⟨l,hl,?_⟩
  intro r t u M E J ht hu htu hs ha hm he hj
  exact h (floor_margin ht hu htu hs ha) (hm.trans hp) (he.trans hr) (hj.trans hr)

end Gauge
end Critical.Shield.Method.Vary
