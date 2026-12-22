import Critical.ResidualTotal

/-! The cutoff in the packing argument grows as the hundredth
root of the logarithmic scale. All constants and the order of the
polynomial prefactor are fixed before taking this limit. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance rsRateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance rsRateTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

variable {n : ℕ} {S x q₀ m : ℝ}

def radius (S : ℝ) := S^(1/100:ℝ)

theorem radius_top : Tendsto radius atTop atTop :=
  tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/100)

theorem distant (C D : ℝ) (n : ℕ) (hk : 0 < κ) :
    ∀ᶠ S in atTop, ∀ {q₀ x B E : ℝ}, 1 ≤ S*q₀ → 1 ≤ x → 1 ≤ B → E ≤ C*S^n →
    32*D ≤ radius S ∧ E*Real.exp (-(κ/64)*radius S) ≤ B*(q₀*x)^2 := by
  let l := 100*(n+2)
  have ht := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑l:ℝ)
    (κ/64) (by positivity)).comp radius_top).const_mul C
  rw [mul_zero] at ht
  filter_upwards [eventually_gt_atTop (0:ℝ),radius_top.eventually (eventually_ge_atTop (32*D)),
    ht.eventually (ge_mem_nhds zero_lt_one)] with S hs hd hh
  intro q₀ x B E hq hx hb he
  refine ⟨hd,?_⟩
  have hr : radius S ^ 100 = S := by
    unfold radius
    rw [← Real.rpow_mul_natCast hs.le]
    norm_num
  change C*(radius S^(l:ℝ)*Real.exp (-(κ/64)*radius S)) ≤ 1 at hh
  rw [Real.rpow_natCast,show l=100*(n+2) from rfl,pow_mul,hr,pow_add] at hh
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hs)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he
    (Real.exp_pos _).le) (sq_nonneg _)).trans ?_
  have hi : 1 ≤ (q₀*x*S)^2 := by
    rw [show q₀*x*S=S*q₀*x by ring]
    exact one_le_pow₀ (one_le_mul_of_one_le_of_one_le hq hx)
  rw [mul_assoc B,← mul_pow]
  exact (le_trans (le_of_eq (by ring)) hh).trans
    (one_le_mul_of_one_le_of_one_le hb hi)

theorem row_growth (hs : 1 ≤ S) (κ : ℝ) :
    row (radius S) κ ^ 3 ≤ (81+packing (κ/192))^3*S^(1/4:ℝ) := by
  have hp := zero_lt_one.trans_le hs
  have hh : 1 ≤ radius S := Real.one_le_rpow hs (by norm_num)
  have hr := zero_le_one.trans hh
  have hk : 0 ≤ packing (κ/192) := tsum_nonneg fun _ => by unfold shell;positivity
  have he : row (radius S) κ ≤ (81+packing (κ/192))*radius S^4 := by
    rw [row,add_mul]
    refine add_le_add ?_ (le_mul_of_one_le_right hk (one_le_pow₀ hh))
    refine (pow_le_pow_left₀ (by positivity)
      (by linarith only [hh] : 2*radius S+1 ≤ 3*radius S) 4).trans_eq ?_
    ring
  refine (pow_le_pow_left₀ (row_nn _ _) he 3).trans ?_
  rw [mul_pow,← pow_mul,radius,← Real.rpow_mul_natCast hp.le]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hs (by norm_num)) (by positivity)

end Residual

end Critical.Trajectory.FirstContact.Outer
