import Critical.ResidualClose

/-! The cutoff in the packing argument grows as the 2400th
root of the logarithmic scale. All constants and the order of the
polynomial prefactor are fixed before taking this limit. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance orReadRateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance orReadRateTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

def readRadius (S : ℝ) := S^(1/2400:ℝ)

theorem readRadius_top : Tendsto readRadius atTop atTop :=
  tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2400)

theorem read_distant (C D : ℝ) (n : ℕ) (hk : 0 < κ) :
    ∀ᶠ S in atTop, ∀ {q₀ x B E : ℝ}, 1 ≤ S*q₀ → 1 ≤ x → 1 ≤ B → E ≤ C*S^n →
    32*D ≤ readRadius S ∧ E*Real.exp (-(κ/64)*readRadius S) ≤ B*(q₀*x)^2 := by
  let l := 2400*(n+2)
  have ht := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑l:ℝ)
    (κ/64) (by positivity)).comp readRadius_top).const_mul C
  rw [mul_zero] at ht
  filter_upwards [eventually_gt_atTop (0:ℝ),readRadius_top.eventually (eventually_ge_atTop (32*D)),
    ht.eventually (ge_mem_nhds zero_lt_one)] with S hs hd hh
  intro q₀ x B E hq hx hb he
  refine ⟨hd,?_⟩
  have hr : readRadius S ^ 2400 = S := by
    unfold readRadius
    rw [← Real.rpow_mul_natCast hs.le]
    norm_num
  change C*(readRadius S^(l:ℝ)*Real.exp (-(κ/64)*readRadius S)) ≤ 1 at hh
  rw [Real.rpow_natCast,show l=2400*(n+2) from rfl,pow_mul,hr,pow_add] at hh
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hs)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he
    (Real.exp_pos _).le) (sq_nonneg _)).trans ?_
  have hi : 1 ≤ (q₀*x*S)^2 := by
    rw [show q₀*x*S=S*q₀*x by ring]
    exact one_le_pow₀ (one_le_mul_of_one_le_of_one_le hq hx)
  rw [mul_assoc B,← mul_pow]
  exact (le_trans (le_of_eq (by ring)) hh).trans
    (one_le_mul_of_one_le_of_one_le hb hi)

theorem read_row (hs : 1 ≤ S) (κ : ℝ) :
    row (readRadius S) κ ^ 3 ≤ (81+packing (κ/192))^3*S^(1/200:ℝ) := by
  have hp := zero_lt_one.trans_le hs
  have hh : 1 ≤ readRadius S := Real.one_le_rpow hs (by norm_num)
  have hr := zero_le_one.trans hh
  have hk : 0 ≤ packing (κ/192) := tsum_nonneg fun _ => by unfold shell;positivity
  have he : row (readRadius S) κ ≤ (81+packing (κ/192))*readRadius S^4 := by
    rw [row,add_mul]
    refine add_le_add ?_ (le_mul_of_one_le_right hk (one_le_pow₀ hh))
    refine (pow_le_pow_left₀ (by positivity)
      (by linarith only [hh] : 2*readRadius S+1 ≤ 3*readRadius S) 4).trans_eq ?_
    ring
  refine (pow_le_pow_left₀ (row_nn _ _) he 3).trans ?_
  rw [mul_pow,← pow_mul,readRadius,← Real.rpow_mul_natCast hp.le]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hs (by norm_num)) (by positivity)

theorem read_row_final (C κ : ℝ) :
    ∀ᶠ S : ℝ in atTop, ∀ {N A : ℝ}, 1 ≤ N → S ≤ 2*N →
      12*(C*A^2)^2*row (readRadius S) κ ^ 3 ≤ (N^(1/100:ℝ)*A^2/16)^2 := by
  let B := (81+packing (κ/192))^3
  have ht := tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/200)
  filter_upwards [eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (4:ℝ),ht.eventually (eventually_ge_atTop (12*C^2*B*16^2))] with S hs h4 hb
  intro N A hn hu
  have hp := zero_lt_one.trans_le hs
  have hN := zero_lt_one.trans_le hn
  have hm : S^(1/200:ℝ)*S^(1/200:ℝ) ≤ (N^(1/100:ℝ))^2 := by
    rw [← Real.rpow_add hp,← Real.rpow_mul_natCast hN.le]
    refine (Real.rpow_le_rpow hp.le
      (show S ≤ N^2 by nlinarith only [hu,hn,h4]) (by norm_num)).trans_eq ?_
    · rw [← Real.rpow_natCast_mul hN.le];norm_num
  refine (mul_le_mul_of_nonneg_left (read_row hs κ) (by positivity : 0 ≤ 12*(C*A^2)^2)).trans ?_
  calc
    _ = (12*C^2*B*16^2)*S^(1/200:ℝ)*((A^2/16)^2) := by unfold B; ring
    _ ≤ (N^(1/100:ℝ))^2*((A^2/16)^2) :=
      mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hb (by positivity)).trans hm)
        (sq_nonneg _)
    _ = _ := by ring

end Residual

end Critical.Trajectory.FirstContact.Outer


