import Critical.TransitMomentBound
import Critical.TransitMomentScale

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set
open scoped FixedMass NNReal InnerProductSpace
local instance transitMomentThresholdInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
namespace Gauge.Strip
open Alarm.OffBall
open scoped MeasureTheory ProbabilityTheory

theorem cubesize (n : ℕ) : (Fintype.card (Cubes n) : ℝ) = (n:ℝ)^4 := by
  simp [Cubes,Fintype.card_fun]

theorem threshold (C : ℝ) (hc : 0 ≤ C) :
    ∀ᶠ A in atTop, ∀ {S U : ℝ} {M n : ℕ},
      Real.exp (-A) ≤ S → S ≤ 1 → U ≤ Real.exp (-20*A) →
      (M:ℝ) ≤ A^20 → (n:ℝ)*Real.sqrt S ≤ 2 →
      (M:ℝ) ≤ Real.exp A ∧
        (M:ℝ)*(C*A^4*S*A*(constant₁*(n:ℝ)^2+constant₂)) +
          (Fintype.card (Cubes n):ℝ)*(195^2*3*U) ≤ A^26 := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (C*(4*constant₁+constant₂) + 16*(195^2*3)),
    Room.polynomial_margin 1 20 (by norm_num : (-1:ℝ) < 0)] with A ha ha' hA
  intro S U M n hS hs hu hm hn
  have hp := (Real.exp_pos _).trans_le hS
  have h₁ : 0 ≤ constant₁ := by unfold constant₁; positivity
  have h₂ : 0 ≤ constant₂ := by unfold constant₂; positivity
  have h₃ := zero_lt_one.trans_le ha
  have hb : (n:ℝ)^2*S ≤ 4 := by
    have hh := pow_le_pow_left₀ (by positivity) hn 2
    rw [mul_pow,Real.sq_sqrt hp.le] at hh
    exact hh.trans_eq (by norm_num)
  have he : U ≤ S^2 := by
    refine hu.trans ?_
    rw [sq]
    exact (le_trans (Real.exp_le_exp.mpr (by linarith only [h₃] : -20*A ≤ -A + -A))
      (Real.exp_add ..).le).trans (mul_self_le_mul_self (Real.exp_pos _).le hS)
  refine ⟨hm.trans (by simpa only [one_mul,neg_zero,zero_mul,Real.exp_zero,mul_one,
    neg_neg] using hA),?_⟩
  have hg : S*(constant₁*(n:ℝ)^2+constant₂) ≤ 4*constant₁+constant₂ := by
    linarith only [mul_le_mul_of_nonneg_left hb h₁,mul_le_of_le_one_left h₂ hs]
  have hw : (n:ℝ)^4*U ≤ 16 := by
    calc
      _ ≤ (n:ℝ)^4*S^2 := mul_le_mul_of_nonneg_left he (by positivity)
      _ = ((n:ℝ)^2*S)^2 := by ring
      _ ≤ 4^2 := pow_le_pow_left₀ (by positivity) hb 2
      _ = _ := by norm_num
  have hx : (M:ℝ)*(C*A^4*S*A*(constant₁*(n:ℝ)^2+constant₂)) ≤
      C*(4*constant₁+constant₂)*A^25 := by
    calc
      _ = (M:ℝ)*(C*A^5)*(S*(constant₁*(n:ℝ)^2+constant₂)) := by ring
      _ ≤ A^20*(C*A^5)*(4*constant₁+constant₂) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hm (by positivity)) hg (by positivity)
          (by positivity)
      _ = _ := by ring
  rw [cubesize]
  linarith only [hx,hw,one_le_pow₀ (n:=25) ha,mul_le_mul_of_nonneg_right ha'
    (by positivity : 0 ≤ A^25)]
end Gauge.Strip
end Critical.Shield.Method.Vary
