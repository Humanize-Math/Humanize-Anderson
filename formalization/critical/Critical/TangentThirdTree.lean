import Critical.TangentThirdSurface
import Critical.OriginReadRate

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance r3TreeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance r3TreeTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}


open Modulation ProbabilityTheory
namespace Residual
open Tangent.Cubic (avg)
local notation "τ₃" => Tangent.Cubic.triple
variable {Z F G J : Ω → ℂ} {L E t w : ℝ}

open Shield.Alarm Shield.Alarm.Mass
open Shield.Method.Vary.Gauge.Shot (Scale)
open Tangent.Origin (root hundred grows)
open scoped ENNReal
variable {x x' : UnitTorus} {R κ τ ε g : ℝ} {Λ : Ω → ℝ}

namespace ThirdLocal
variable {q d s b : ℝ} {a r ξ η l k : Op} {u v : H}

theorem radius_small (hk : 0 < κ) (D : ℝ) :
    ∀ᶠ t : ℝ in atTop, 132*D ≤ readRadius t ∧
      t^(1000:ℤ)*Real.exp (-(κ/264)*readRadius t) ≤ t^(-300:ℤ) := by
  let n := 2400*1300
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑n:ℝ)
    (κ/264) (by positivity)).comp readRadius_top
  filter_upwards [readRadius_top.eventually (eventually_ge_atTop (132*D)),
    ht.eventually (ge_mem_nhds zero_lt_one),eventually_gt_atTop (0:ℝ)] with t hd hh hp
  refine ⟨hd,?_⟩
  have hr : readRadius t ^ 2400 = t := by
    unfold readRadius
    rw [← Real.rpow_mul_natCast hp.le]
    norm_num
  change readRadius t^(n:ℝ)*Real.exp (-(κ/264)*readRadius t) ≤ 1 at hh
  rw [Real.rpow_natCast,show n=2400*1300 by rfl,pow_mul,hr] at hh
  rw [show (-300:ℤ) = -((300:ℕ):ℤ) by rfl,zpow_neg,zpow_natCast,← one_div,
    le_div_iff₀ (by positivity),mul_right_comm,
    ← zpow_natCast t 300,← zpow_add₀ hp.ne']
  simpa only [show (1000:ℤ)+↑(300:ℕ)=↑(1300:ℕ) by decide,zpow_natCast] using hh

theorem radius_fee (κ : ℝ) :
    ∀ᶠ t : ℝ in atTop,
      18*tree (readRadius t) κ*(t^(-42:ℤ))^5 ≤ t^(-204:ℤ) := by
  let k := 4*κ/11
  let c := (81+packing (k/192))^3
  filter_upwards [eventually_ge_atTop c,eventually_ge_atTop (18*84:ℝ)] with t hc hh
  have ht : 1 ≤ t := (by norm_num : (1:ℝ) ≤ 18*84).trans hh
  have hp := zero_lt_one.trans_le ht
  have h₁ : row (readRadius t) k ≤ t := by
    apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) hp.le
    refine (read_row ht k).trans ?_
    have h₀ : t^(1/200:ℝ) ≤ t := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le ht
        (by norm_num : (1/200:ℝ) ≤ 1)
    exact (mul_le_mul hc h₀ (by positivity) hp.le).trans (by
      rw [← sq];exact pow_le_pow_right₀ ht (by decide))
  unfold tree
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul hh (pow_le_pow_left₀ (row_nn _ _) h₁ 5) (pow_nonneg (row_nn _ _) 5) hp.le)
    (by positivity : 0 ≤ (t^(-42:ℤ))^5)).trans_eq ?_
  rw [← pow_succ',← zpow_natCast t,← zpow_natCast (t^(-42:ℤ)),← zpow_mul,← zpow_add₀ hp.ne']
  norm_num

theorem far (hk : 0 < κ) : ∀ᶠ t : ℝ in atTop,
    ∀ R : ℝ, t ≤ R → Scale t (-1600) (Real.exp (-(κ*R))) := by
  have he := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1600:ℝ) κ hk
  filter_upwards [eventually_ge_atTop (2:ℝ),he.eventually (ge_mem_nhds zero_lt_one)]
    with t ht hu
  intro R hR
  apply Scale.weak (k:=1600) ht (Real.exp_pos _).le
  rw [mul_comm]
  change t^(1600:ℝ)*Real.exp (-κ*t) ≤ 1 at hu
  rw [show (1600:ℝ)=↑(1600:ℕ) by norm_num,Real.rpow_natCast,neg_mul] at hu
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_left hR hk.le)))
    (pow_nonneg (zero_le_two.trans ht) _)).trans hu

end ThirdLocal

end Residual
end Critical.Trajectory.FirstContact.Outer
