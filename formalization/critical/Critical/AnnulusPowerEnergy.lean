import Critical.AnnulusPowerBank

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance highEnergyFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000
set_option synthInstance.maxHeartbeats 80000
local notation "UV" => UnitTorusL2
local notation "Field" => C(UnitTorus,ℂ)
local notation "ν" => (volume : Measure UnitTorus)
local notation "Law" => ProbabilityMeasure UnitTorus
variable {μ ρ : Law} {f g : Field} {s t ε : ℝ} {i j k n : ℕ}


variable {P : ℕ → Heat} {F : ℕ → Field} {B : ℝ} {a : ℕ → ℝ}

/-- The error allowance may decay geometrically before reaching its uniform value. -/
structure Schedule16 (P : ℕ → Heat) (F : ℕ → Field) (n : ℕ) (B : ℝ) (a : ℕ → ℝ) : Prop where
  stack : Stack P F
  nn : 0 ≤ B
  start : mass16 (F 1) ≤ a 0 ^ 8 * B
  pos : ∀ i < n, 0 < a i
  small : ∀ i < n, 10^64 * a i ≤ 1/2
  slow : ∀ i, i+1 < n → (a i)^8 ≤ 3/2*(a (i+1))^8
  kill : ∀ i < n, 1-(P i).rate^16 ≤ a i
  increment : ∀ i < n, mass16 (diff F i) ≤ a i ^ 8 * (B+mass16 (F (i+1)))

namespace Schedule16
variable (h : Schedule16 P F n B a)
include h

theorem mono (i : ℕ) : B+mass16 (F i) ≤ B+mass16 (F (i+1)) := by
  have he := (P i).contract16 (F (i+1))
  rw [h.stack.read i] at he
  exact add_le_add le_rfl he

theorem envelope (hi : i < n) :
    geometric16 F i ≤ 10^58*(a i ^ 8 * (B+mass16 (F (i+1)))) := by
  induction i with
  | zero =>
    rw [geometric16]
    have h₁ := mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (mass16_nn (F 1)) : B ≤ _) (show 0 ≤ a 0 ^ 8 by positivity)
    linarith only [h.start,h₁,mass16_nn (F 1)]
  | succ i ih =>
    rw [geometric16]
    have h₁ : 0 ≤ B+mass16 (F (i+1)) := add_nonneg h.nn (mass16_nn _)
    have h₂ := mul_le_mul (h.slow i hi) (h.mono (i+1)) h₁ (by positivity)
    have h₃ : 0 ≤ a (i+1)^8*(B+mass16 (F (i+2))) :=
      mul_nonneg (by positivity) (add_nonneg h.nn (mass16_nn _))
    linarith only [ih (by omega),h₂,h.increment (i+1) hi,h₃]

theorem gain (hi : i < n) :
    mass16 (F (i+1)) - mass16 (F i) ≤ 10^64 * a i * (B + mass16 (F (i+1))) := by
  have hp := h.pos i hi
  have he := (P i).upper16 (F (i+1)) hp.le
  rw [h.stack.read i] at he
  have hr := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h.kill i hi) (by positivity : 0 ≤ a i ^ 7))
    (mass16_nn (F (i+1)))
  apply le_of_mul_le_mul_left _ (show 0 < a i^7 by positivity)
  have hc : 0 ≤ a i^8 * mass16 (F (i+1)) :=
    mul_nonneg (by positivity) (mass16_nn _)
  have hb : 0 ≤ a i^8 * B := mul_nonneg (by positivity) h.nn
  linarith only [he,hr,hc,hb,h.stack.osc16_terminal i,h.envelope hi,h.increment i hi]

theorem step (hi : i < n) :
    B+mass16 (F (i+1)) ≤ (B+mass16 (F i))*Real.exp ((2*10^64)*a i) := by
  have hy : 0 ≤ B+mass16 (F (i+1)) := add_nonneg h.nn (mass16_nn _)
  have h₁ : B+mass16 (F (i+1)) ≤ 2*(B+mass16 (F i)) := by
    linarith only [h.gain hi,mul_le_mul_of_nonneg_right (h.small i hi) hy]
  have hp := h.pos i hi
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _)
    (add_nonneg h.nn (mass16_nn _)))
  linarith only [h.gain hi,mul_le_mul_of_nonneg_left h₁ hp.le]

theorem bound :
    mass16 (F n) ≤ (1+a 0^8)*B * Real.exp ((2*10^64)*∑ i ∈ Finset.range n, a i) := by
  have hh (j : ℕ) (hj : j ≤ n) :
      B+mass16 (F j) ≤ (1+a 0^8)*B * Real.exp ((2*10^64)*∑ i ∈ Finset.range j, a i) := by
    induction j with
    | zero =>
      simp only [Finset.range_zero,Finset.sum_empty,mul_zero,Real.exp_zero,mul_one]
      linarith only [h.mono 0,h.start]
    | succ j ih =>
      rw [Finset.sum_range_succ,mul_add,Real.exp_add,←mul_assoc]
      exact (h.step hj).trans (mul_le_mul_of_nonneg_right (ih (by omega)) (Real.exp_pos _).le)
  exact (le_add_of_nonneg_left h.nn).trans (hh n le_rfl)

end Schedule16

end Critical.Shield.Spatial.Quartic
