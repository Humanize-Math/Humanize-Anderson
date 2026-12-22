import Critical.SpatialRestartFourthLastPower

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance quarticLeakRateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 240000
set_option synthInstance.maxHeartbeats 80000
local notation "UV" => UnitTorusL2
local notation "Field" => C(UnitTorus,ℂ)
local notation "ν" => (volume : Measure UnitTorus)
local notation "Law" => ProbabilityMeasure UnitTorus
variable {μ ρ : Law} {f g : Field} {s t ε : ℝ} {i j k n : ℕ}

open RealAxis RealAxis.HeatSymbol Alarm.Mass Trajectory.FirstContact Decay
variable {G : KineticMatrix} {Z : Type} [MeasurableSpace Z] {β a κ C D B : ℝ} {x y : UnitTorus}


open Alarm Readout Pulse Screen.CutHeat Reset Method.MeanPath Seed
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {L A N M ξ T τ w : ℝ} {q : Plan β} {m : Method q.setup}
  {r d η K ρ : ℝ} {a : Course (Space Ω) m}
  {z : Space Ω} {l : ℕ} {u : UV}
  {o : Optic (Space Ω) β} {hG : matrixCube G (1/8)}


theorem leak_rate (q : Plan β) :
    ∀ᶠ M : ℝ in atTop,
      loss q (⌊M⌋₊:ℝ) ≤ 1/2 ∧ leak q (⌊M⌋₊:ℝ) ≤ M^(-(1:ℝ)) ∧ leak q (⌊M⌋₊:ℝ) ≤ 1 := by
  filter_upwards [eventually_ge_atTop (2:ℝ),eventually_ge_atTop (4*feeFactor q*q.setup.M),
    eventually_ge_atTop (4/β)] with M hm hi hu
  have hp : 0 < M := by linarith
  have hf : M/2 ≤ (⌊M⌋₊:ℝ) := by linarith only [hm,Nat.lt_floor_add_one M]
  have hl := (half_pos hp).trans_le hf
  have hb : leak q (⌊M⌋₊:ℝ) ≤ M^(-(1:ℝ)) := by
    rw [leak,Real.rpow_neg hp.le,Real.rpow_one,←one_div,div_le_div_iff₀ (by positivity) hp]
    linarith only [pow_le_pow_left₀ (half_pos hp).le hf 2,mul_le_mul_of_nonneg_right hi hp.le]
  refine ⟨?_,hb,hb.trans ?_⟩
  · have hβ := q.beta
    refine (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2/β)).trans ?_
    rw [Real.rpow_neg hp.le,Real.rpow_one,←div_eq_mul_inv,div_le_iff₀ hp]
    simp only [div_eq_mul_inv] at hu ⊢
    linarith
  · rw [Real.rpow_neg hp.le,Real.rpow_one,←one_div,div_le_iff₀ hp]
    linarith

theorem micro_height (hm : 1 ≤ M) :
    1 ≤ (⌈3*M⌉₊:ℝ) ∧ (⌈3*M⌉₊:ℝ) ≤ 4*M ∧
      (1:ℝ)/4^⌈3*M⌉₊ ≤ Real.exp (-3*M) := by
  have he := Nat.le_ceil (3*M)
  have hc := (Nat.ceil_lt_add_one (by linarith : 0 ≤ 3*M)).le
  refine ⟨by linarith,by linarith,?_⟩
  rw [neg_mul,Real.exp_neg,←one_div]
  refine one_div_le_one_div_of_le (Real.exp_pos _) ((Real.exp_le_exp.mpr he).trans ?_)
  rw [←mul_one (⌈3*M⌉₊:ℝ),Real.exp_nat_mul]
  have hb : Real.exp (1/2) ≤ 2 := by
    have hx := Real.add_one_le_exp (-(1/2))
    rw [Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _)] at hx
    linarith
  have hh : Real.exp 1 ≤ 4 := by
    rw [show (1:ℝ) = 1/2+1/2 by norm_num,Real.exp_add]
    nlinarith only [hb,Real.exp_pos (1/2)]
  exact pow_le_pow_left₀ (Real.exp_pos _).le hh _

end Critical.Shield.Spatial.Quartic
