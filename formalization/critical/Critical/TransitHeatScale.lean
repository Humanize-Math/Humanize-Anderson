import Critical.TransitHeatAmount
import Critical.TransitCloudNested

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitHeatScaleInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

/-- All source, insertion, boundary and anisotropic tails may be paid at
one Gaussian rate. Constants can depend on the fixed number of exceptional layers. -/
theorem gaussian_envelope (m : Method q.setup) (n d : ℕ) {b K C M c D κ : ℝ}
    (hb : 0 < b) (hC : 0 ≤ C) (hM : 0 ≤ M) (hc : 0 < c) (hκ : 0 < κ) :
    ∃ α : ℝ, 0 < α ∧ ∀ᶠ A in atTop,
      Envelope m A d K (α*A) C (M*Real.exp (-c*aperture A n)) (A^(d+2)) ∧
      Real.exp (-(2*b/3)*aperture A n)*K ≤ Real.exp (-(α*A)*A) ∧
      D*Real.exp (18*A)*Real.exp (-κ*aperture A n) ≤ Real.exp (-(α*A)*A) ∧
      α*A^2 ≤ aperture A n ∧ 2 ≤ aperture A n := by
  let r := 1/(2*((n:ℝ)+1))
  let α := min (min (1/25600) r) (min ((2*b/3)*r/2) (min (κ*r/2) (c*r/4)))
  have hr : 0 < r := by unfold r; positivity
  have ha : 0 < α := by unfold α; positivity
  have h₀ : α ≤ 1/25600 := (min_le_left _ _).trans (min_le_left _ _)
  have h₁ : α ≤ r := (min_le_left _ _).trans (min_le_right _ _)
  have h₂ : α ≤ (2*b/3)*r/2 := (min_le_right _ _).trans (min_le_left _ _)
  have h₃ : α ≤ κ*r/2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have h₄ : α ≤ c*r/4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨α,ha,?_⟩
  filter_upwards [envelope m n d K hC (le_refl (0:ℝ)) hM hc,
    eventually_ge_atTop (4*((n:ℝ)+1)),eventually_ge_atTop (19/α),
    eventually_ge_atTop K,eventually_ge_atTop D,eventually_ge_atTop (M/(10*q.setup.δ))]
    with A e hA hu hK hD hL
  have ht := zero_lt_one.trans_le e.length
  have hβ : 19*A ≤ α*A^2 := by
    have := mul_le_mul_of_nonneg_right ((div_le_iff₀ ha).mp hu) ht.le
    linarith only [this]
  have hq : 4 ≤ A := by linarith only [hA,Nat.cast_nonneg (α := ℝ) n]
  have hπ : aperture A n = r*A^2 := by unfold r aperture; ring
  have hl : A ≤ Real.exp A := by linarith only [Real.add_one_le_exp A]
  have hpow := sq_nonneg A
  refine ⟨⟨e.length,e.large,Real.exp_le_one_iff.mpr (by rw [neg_mul]; exact neg_nonpos.mpr (by positivity)),
    e.preimage,e.column,e.amount,e.drift,e.response,e.length_ratio,
    e.count,?_,?_⟩,?_,?_,?_,aperture_large hA⟩
  · have hs : (A/2)^2 ≤ (⌊A⌋₊:ℝ)^2 :=
      pow_le_pow_left₀ (by positivity) (by linarith only [hq,Nat.lt_floor_add_one A]) _
    unfold leak
    refine (mul_le_mul_of_nonneg_right (hq.trans hl) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith only [hβ,mul_le_mul_of_nonneg_right h₀ hpow,hs,ht]
  · rw [Real.sqrt_le_iff,mul_div_right_comm]
    refine ⟨(Real.exp_pos _).le,?_⟩
    refine (mul_le_mul_of_nonneg_right (hL.trans hl) (Real.exp_pos _).le).trans ?_
    rw [pow_two,← Real.exp_add,← Real.exp_add,Real.exp_le_exp,hπ]
    linarith only [hβ,mul_le_mul_of_nonneg_right h₄ hpow,ht]
  · refine (mul_le_mul_of_nonneg_left (hK.trans hl) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp,hπ]
    linarith only [hβ,mul_le_mul_of_nonneg_right h₂ hpow,ht]
  · refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hD.trans hl) (Real.exp_pos _).le) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp,hπ]
    linarith only [hβ,mul_le_mul_of_nonneg_right h₃ hpow]
  · exact (mul_le_mul_of_nonneg_right h₁ hpow).trans_eq hπ.symm

end Gauge
end Critical.Shield.Method.Vary
