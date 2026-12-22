import Critical.ResidualExact

/-! Payment for localization at polynomially growing
operator norms. The power is independent of the contact index. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance rsGrowthFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance rsGrowthTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}

open TwoLoop.Return
local notation "I" => Grid 4
variable (k : I)

variable (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) {δ : ℝ} (y : Contact Ω δ)
  {v a b d t p c γ : ℝ}

open Ward Modulation
local notation "ν" => (volume : Measure UnitTorus)
variable {U : Ω → H} {T : Ω → Op}

namespace Residual
open Born Shield.Alarm ProbabilityTheory

open Trajectory (centeredRead)
variable {F G Z : Ω → ℂ}

open Mass
variable {w M₀ E κ L : ℝ} {p₀ : Seed.Cover w}

open Shield.Method
variable {j : ℕ} {R V J : ℝ} {x x' : UnitTorus} {T₀ : Ω → Tape j}


theorem full_growth {s : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C) (hd : 0 < δ)
    (hs : 1 ≤ s) :
    fullPrice A (B*s) C δ ≤ fullPrice A B C δ*s^3 := by
  let d := statePrice B δ
  have hn := zero_le_one.trans hs
  have hp : 0 ≤ d := by unfold d statePrice; positivity
  have h₁ : statePrice (B*s) δ ≤ d*s := by unfold d statePrice;rw [mul_div_right_comm];linarith only [hs]
  have h₂ : d*s ≤ d*s^2 := mul_le_mul_of_nonneg_left (le_self_pow₀ hs (by decide)) hp
  have h₃ : 256*(B*s)^2*C ≤ 256*B^2*C*s^3 := by
    rw [show 256*(B*s)^2*C = 256*B^2*C*s^2 by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs (by decide)) (by positivity)
  have he : nearPrice A (B*s) C δ ≤ nearPrice A B C δ*s^3 := by
    have hu : 0 ≤ A*(d*s^2)+32*(B*s)^2*C := by positivity
    refine (mul_le_mul (add_le_add (mul_le_mul_of_nonneg_left (h₁.trans h₂) ha) (le_refl _))
      h₁ (by unfold statePrice; positivity) hu).trans_eq ?_
    unfold nearPrice d
    ring
  rw [fullPrice,fullPrice,add_mul]
  exact add_le_add h₃ he

theorem total_growth {s U : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C) (hd : 0 < δ)
    (hu : 0 ≤ U) (hs : 1 ≤ s) :
    fullPrice A (B*s) C δ+U ≤ (fullPrice A B C δ+U)*s^3 := by
  rw [add_mul]
  exact add_le_add (full_growth ha hb hc hd hs) (le_mul_of_one_le_right hu (one_le_pow₀ hs))


end Residual

end Critical.Trajectory.FirstContact.Outer
