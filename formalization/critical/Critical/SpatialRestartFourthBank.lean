import Critical.SpatialRestartFourthStack

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance quarticBankFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 240000
set_option synthInstance.maxHeartbeats 80000
local notation "UV" => UnitTorusL2
local notation "Field" => C(UnitTorus,ℂ)
local notation "ν" => (volume : Measure UnitTorus)
local notation "Law" => ProbabilityMeasure UnitTorus
variable {μ ρ : Law} {f g : Field} {s t ε : ℝ} {i j k n : ℕ}

/-- Weighted envelope of the fourth powers of the dyadic increments. -/
def geometric (F : ℕ → Field) : ℕ → ℝ
  | 0 => 4*mass (F 1)
  | j+1 => geometric F j/2 + 983040*mass (diff F (j+1))

theorem geometric_nn (F : ℕ → Field) (n : ℕ) : 0 ≤ geometric F n := by
  induction n with
  | zero => rw [geometric]; exact mul_nonneg (by norm_num) (mass_nn _)
  | succ n ih =>
    rw [geometric]
    exact add_nonneg (by positivity) (mul_nonneg (by norm_num) (mass_nn _))

theorem geometric_sum (F : ℕ → Field) (n : ℕ) :
    (∑ i ∈ Finset.range n, geometric F i) + 2*geometric F n ≤
      8*mass (F 1) + 1966080*∑ i ∈ Finset.range n, mass (diff F (i+1)) := by
  induction n with
  | zero => simp [geometric]; linarith
  | succ n ih =>
    simp only [Finset.sum_range_succ, geometric]
    linarith only [ih]

namespace Stack
variable {P : ℕ → Heat} {F : ℕ → Field} (h : Stack P F)
include h

theorem osc_bank (hi : i ≤ n) :
    4^(n-i)*osc (P n).law (F i) ≤ geometric F i := by
  induction i with
  | zero =>
    have he := h.osc_scaled (Nat.zero_le n) (F 1)
    rw [h.read 0] at he
    exact he
  | succ i ih =>
    have hh := osc_mix (P n).law (F i) (diff F i)
    rw [show F i + diff F i = F (i+1) by unfold diff;abel] at hh
    have hc := mul_le_mul_of_nonneg_left hh (pow_nonneg (by norm_num : (0:ℝ) ≤ 4) (n-(i+1)))
    have he := ih (by omega)
    rw [show n-i=n-(i+1)+1 by omega,pow_succ] at he
    simp only [geometric]
    linarith only [hc,he,h.osc_diff hi]

theorem osc_terminal (n : ℕ) :
    osc (P n).law (F (n+1)) ≤ 2*geometric F n + 512*mass (diff F n) := by
  have hh := osc_mix (P n).law (F n) (diff F n)
  rw [show F n + diff F n = F (n+1) by unfold diff; abel] at hh
  have he := h.osc_bank (le_refl n)
  rw [Nat.sub_self,pow_zero,one_mul] at he
  linarith only [hh,he,(P n).dissipate (diff F n),mass_nn ((P n).push (diff F n))]

theorem osc_sum (n : ℕ) :
    (∑ i ∈ Finset.range n, osc (P i).law (F (i+1))) ≤
      16*mass (F 1) + 4000000*∑ i ∈ Finset.range n, mass (diff F i) := by
  cases n with
  | zero => simp;exact mass_nn _
  | succ n =>
    have hh := Finset.sum_le_sum (s:=Finset.range (n+1)) fun i _ => h.osc_terminal i
    rw [Finset.sum_add_distrib,← Finset.mul_sum,←Finset.mul_sum] at hh
    have he := geometric_sum F n
    have h₀ : 0 ≤ ∑ i ∈ Finset.range n, mass (diff F (i+1)) := Finset.sum_nonneg fun _ _ => mass_nn _
    rw [Finset.sum_range_succ (f:=geometric F), Finset.sum_range_succ' (f:=fun i => mass (diff F i))] at hh
    rw [Finset.sum_range_succ' (f:=fun i => mass (diff F i))]
    linarith only [hh,he,h₀,mass_nn (diff F 0),geometric_nn F n]

end Stack

end Critical.Shield.Spatial.Quartic
