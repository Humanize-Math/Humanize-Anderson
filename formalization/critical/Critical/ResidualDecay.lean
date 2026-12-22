import Critical.ResidualRate

/-! The variance target is uniform in the smaller end of
the strip and in all allowed comparison exponents. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance rsDecayFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance rsDecayTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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


theorem amplitude_four {S q x : ℝ} (hs : 1 ≤ S) (hq : 0 < q)
    (hu : q ≤ 64/S) (hx : 1 ≤ x) (hb : x ≤ S^(1/8:ℝ)) :
    (q*x)^4 ≤ q^3*(64/S^(1/2:ℝ)) := by
  have hp := zero_lt_one.trans_le hs
  have h₀ : x^4 ≤ S^(1/2:ℝ) := by
    refine (pow_le_pow_left₀ (zero_le_one.trans hx) hb 4).trans_eq ?_
    rw [← Real.rpow_mul_natCast hp.le]
    norm_num
  have h₁ : q*x^4 ≤ 64/S^(1/2:ℝ) := by
    refine (mul_le_mul hu h₀ (by positivity) (by positivity)).trans_eq ?_
    rw [div_mul_eq_mul_div,div_eq_div_iff (by positivity) (by positivity),mul_assoc,
      ← Real.rpow_add hp]
    norm_num
  rw [mul_pow,pow_succ q 3,mul_assoc]
  exact mul_le_mul_of_nonneg_left h₁ (by positivity)

theorem final_rate (B κ : ℝ) :
    ∀ᶠ S in atTop, ∀ {q x m d : ℝ}, 0 < q → q ≤ 64/S → 1 ≤ x → x ≤ S^(1/8:ℝ) →
      1 ≤ m → m ≤ S → 0 < d → d ≤ 1/100 →
      12*(B*(q*x)^2)^2*(row (radius S) κ)^3 < q*(q*m^(-d)/16384)^2 := by
  let C := (81+packing (κ/192))^3
  have hc : 0 ≤ C := by
    have hh : 0 ≤ packing (κ/192) := tsum_nonneg fun _ => by unfold shell;positivity
    unfold C;positivity
  have ht := tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/8)
  filter_upwards [eventually_ge_atTop (1:ℝ),ht.eventually
    (eventually_gt_atTop (12*B^2*64*C*16384^2))] with S hs hh
  intro q x m d hq hu hx hb hm hm' hd hd'
  have hp := zero_lt_one.trans_le hs
  have hf : 12*B^2*64*C*S^(1/4:ℝ)/S^(1/2:ℝ) < (m^(-d))^2/16384^2 := by
    have hw : S^(-(1/8:ℝ)) ≤ (m^(-d))^2 := by
      refine le_trans ?_ (pow_le_pow_left₀ (by positivity)
        (Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hm) hm' (neg_nonpos.mpr hd.le)) 2)
      rw [← Real.rpow_mul_natCast hp.le]
      exact Real.rpow_le_rpow_of_exponent_le hs (by push_cast;linarith only [hd'])
    apply (lt_div_iff₀ (by norm_num : (0:ℝ) < 16384^2)).mpr
    calc
      _ = 12*B^2*64*C*16384^2*(S^(1/4:ℝ)/S^(1/2:ℝ)) := by ring
      _ < S^(1/8:ℝ)*(S^(1/4:ℝ)/S^(1/2:ℝ)) := mul_lt_mul_of_pos_right hh (by positivity)
      _ = S^(-(1/8:ℝ)) := by rw [← Real.rpow_sub hp,← Real.rpow_add hp];norm_num
      _ ≤ _ := hw
  have hh' := mul_lt_mul_of_pos_left hf (show 0 < q^3 by positivity)
  rw [mul_pow,← pow_mul,show (2:ℕ)*2=4 by decide]
  have hr := row_nn (radius S) κ
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (amplitude_four hs hq hu hx hb) (sq_nonneg B)) (by norm_num : (0:ℝ) ≤ 12))
    (row_growth hs κ) (by positivity) (by positivity)).trans_lt ?_
  unfold C at hh'
  exact lt_of_eq_of_lt (by ring) (lt_of_lt_of_eq hh' (by ring))

end Residual

end Critical.Trajectory.FirstContact.Outer
