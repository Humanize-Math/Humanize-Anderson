import Critical.AnnulusPowerStack

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance highBankFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000
set_option synthInstance.maxHeartbeats 80000
local notation "UV" => UnitTorusL2
local notation "Field" => C(UnitTorus,ℂ)
local notation "ν" => (volume : Measure UnitTorus)
local notation "Law" => ProbabilityMeasure UnitTorus
variable {μ ρ : Law} {f g : Field} {s t ε : ℝ} {i j k n : ℕ}


/-- Weighted envelope of the remainder16 powers of the dyadic increments. -/
def geometric16 (F : ℕ → Field) : ℕ → ℝ
  | 0 => 65536*mass16 (F 1)
  | j+1 => geometric16 F j/2 + (65536*15*33^32)*mass16 (diff F (j+1))

theorem geometric16_nn (F : ℕ → Field) (n : ℕ) : 0 ≤ geometric16 F n := by
  induction n with
  | zero => rw [geometric16]; exact mul_nonneg (by norm_num) (mass16_nn _)
  | succ n ih =>
    rw [geometric16]
    exact add_nonneg (by positivity) (mul_nonneg (by norm_num) (mass16_nn _))

namespace Stack
variable {P : ℕ → Heat} {F : ℕ → Field} (h : Stack P F)
include h

theorem osc16_bank (hi : i ≤ n) :
    4^(n-i)*osc16 (P n).law (F i) ≤ geometric16 F i := by
  induction i with
  | zero =>
    have he := h.osc16_scaled (Nat.zero_le n) (F 1)
    rw [h.read 0] at he
    exact he
  | succ i ih =>
    have hh := osc16_mix (P n).law (F i) (diff F i)
    rw [show F i + diff F i = F (i+1) by unfold diff;abel] at hh
    have hc := mul_le_mul_of_nonneg_left hh (pow_nonneg (by norm_num : (0:ℝ) ≤ 4) (n-(i+1)))
    have he := ih (by omega)
    rw [show n-i=n-(i+1)+1 by omega,pow_succ] at he
    simp only [geometric16]
    linarith only [hc,he,h.osc16_diff hi]

theorem osc16_terminal (n : ℕ) :
    osc16 (P n).law (F (n+1)) ≤ 2*geometric16 F n + (65536*33^16)*mass16 (diff F n) := by
  have hh := osc16_mix (P n).law (F n) (diff F n)
  rw [show F n + diff F n = F (n+1) by unfold diff; abel] at hh
  have he := h.osc16_bank (le_refl n)
  rw [Nat.sub_self,pow_zero,one_mul] at he
  linarith only [hh,he,(P n).dissipate16 (diff F n),mass16_nn ((P n).push (diff F n))]

end Stack

end Critical.Shield.Spatial.Quartic
