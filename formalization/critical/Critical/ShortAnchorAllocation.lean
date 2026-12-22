import Critical.ShortAnchorMean

/-! Accounting for the three estimates. The constants are independent
of both the radius and the anisotropy of the record. -/
noncomputable section
namespace Critical.ShortTest.ShortAt
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Alarm Filter HeatVectors
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 240000

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {N D ξ a w : ℝ} {b : Record.Band φ W N D ξ a}
  (y : ShortAt b w) (hw : 0 < w) (h₁ : w ≤ 1) (z : Record.Box)

local notation "d₀" => y.random hw h₁ z
local notation "e₀" => y.heated hw h₁ z
local notation "μ₀" => (normalProduct P : Measure (Ω × ℝ))
local notation "ν₀" => (volume : Measure UnitTorus)
local notation "r₀" => y.rawDensity hw h₁ z (μ₀)
local notation "f₀" => preProfile hw h₁ z


def allocation (B K T : ℝ) :=
  max (B^10*K) (max (2*B^12*K) (8*Real.pi*T*B^9*(K+6*K^2)))

namespace Allocation
variable {B K T : ℝ} (hb : 0 ≤ B) (hk : 0 ≤ K) (ht : 0 ≤ T) (hn : 1 ≤ N)

include hn in
private theorem debit {p A C : ℝ} (ha : 0 ≤ A) (hc : A ≤ C) (hp : p ≤ -201/100) :
    A*N^p ≤ ShortTest.price N C := by
  have hn' := zero_lt_one.trans_le hn
  rw [ShortTest.price,mul_assoc,inv_pow,← Real.rpow_two,← Real.rpow_neg hn'.le,
    ← Real.rpow_add hn']
  exact mul_le_mul hc (Real.rpow_le_rpow_of_exponent_le hn (by linarith)) (by positivity)
    (ha.trans hc)

include hn hk hw in
theorem central :
    (B^4/w^4)*(B^4/w^4)*(B^2*(K*w^8*N^(-(17/8:ℝ)))) ≤
      ShortTest.price N (allocation B K T) := by
  refine Eq.trans_le ?_ (debit hn (by positivity : 0 ≤ B^10*K)
    (le_max_left _ _) (by norm_num : -(17/8:ℝ) ≤ -201/100))
  field_simp
  ring

include hn hk hw in
theorem fourth :
    (B^4/w^4)*(2*N^(1/25:ℝ)*B^6/w^8)*(B^2*(K*w^12*N^(-(17/8:ℝ)))) ≤
      ShortTest.price N (allocation B K T) := by
  refine Eq.trans_le ?_ (debit hn (by positivity : 0 ≤ 2*B^12*K)
    (le_max_of_le_right (le_max_left _ _)) (by norm_num : 1/25+ -(17/8:ℝ) ≤ -201/100))
  rw [Real.rpow_add (zero_lt_one.trans_le hn)]
  field_simp
  ring

include hn hb hk ht hw in
theorem mixed :
    (B^4/w^4)*(4*N^(1/25:ℝ)*(2*Real.pi*T*N^(-(49/100:ℝ)))*B^3/w^4)*
      (B^2*((K+6*K^2)*w^8*N^(-(2:ℝ)))) ≤ ShortTest.price N (allocation B K T) := by
  refine Eq.trans_le ?_ (debit hn (by positivity : 0 ≤ 8*Real.pi*T*B^9*(K+6*K^2))
    (le_max_of_le_right (le_max_right _ _))
      (by norm_num : 1/25+ -(49/100:ℝ)+ -(2:ℝ) ≤ -201/100))
  have hs := zero_lt_one.trans_le hn
  rw [Real.rpow_add hs,Real.rpow_add hs]
  field_simp
  ring

include hn hk in
theorem third {c : ℝ} (hc : 0 ≤ c) (hu : c ≤ K/N) :
    K*w^8*N^(-(17/8:ℝ)) + c^2*w^8*6 ≤ (K+6*K^2)*w^8*N^(-(2:ℝ)) := by
  have hs := zero_lt_one.trans_le hn
  refine (add_le_add (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn
    (by norm_num : -(17/8:ℝ) ≤ -(2:ℝ))) (by positivity))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc hu 2)
        (by positivity : 0 ≤ w^8)) (by norm_num : (0:ℝ) ≤ 6))).trans_eq ?_
  rw [Real.rpow_neg hs.le,Real.rpow_two]
  ring

end Allocation

structure Masses (K ρ : ℝ) where
  a : ℝ
  leading : ρ/N ≤ a
  size : a ≤ K/N
  third : (∫ p, |residual₃ hw z (r₀) a p| ∂tripleLaw) ≤ K*w^8*N^(-(17/8:ℝ))
  fourth : (∫ p, |(r₀).connected p| ∂fourthLaw) ≤ K*w^12*N^(-(17/8:ℝ))

end Critical.ShortTest.ShortAt
