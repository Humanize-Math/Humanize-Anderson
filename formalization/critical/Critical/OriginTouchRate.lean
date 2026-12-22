import Critical.OriginTouchBoard

import Critical.OriginReadRate

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovBeamTouchRateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ovBeamTouchRateTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}

open TwoLoop.Return
local notation "I" => PAM4D.Grid 4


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



variable {S₁ S₂ : Tape j → Op}


open Shield.Method.Vary.Gauge.Shot

namespace Touch
open scoped ENNReal
variable (ψ : UnitTorusMollifier) {l s K : ℝ} {Λ : Ω → ℝ} 

variable {S : ℝ}

theorem distant_tail (T : ℝ) (hk : 0 < κ) :
    ∀ᶠ S : ℝ in atTop, ∀ {A E : ℝ}, 0 ≤ A → A ≤ T*S → 1 ≤ E*S →
      A^2*(Real.exp (-(κ*S))*S^6 + S^6*(S^64)⁻¹) ≤ E^2 := by
  have hh := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (10:ℝ)
    κ hk).const_mul (T^2)
  have ht := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 54)).const_mul (T^2)
  rw [mul_zero] at hh ht
  filter_upwards [hh.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/2)),
    ht.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/2)),
    eventually_gt_atTop (0:ℝ)] with S h₁ h₂ hs
  intro A E ha hb he
  rw [show (10:ℝ) = ((10:ℕ):ℝ) by norm_num,Real.rpow_natCast] at h₁
  rw [Real.rpow_neg hs.le,show (54:ℝ) = ((54:ℕ):ℝ) by norm_num,Real.rpow_natCast] at h₂
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hs)
  rw [← mul_pow E S]
  refine le_trans ?_ (one_le_pow₀ he)
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hb 2) (by positivity)) (sq_nonneg _)).trans ?_
  have hi : S^10*(S^64)⁻¹ = (S^54)⁻¹ := by field_simp; ring
  rw [← hi] at h₂
  simp only [neg_mul] at h₁
  linarith only [h₁,h₂]

theorem tail_growth (hd : 0 ≤ D) (hs : 1 ≤ S) :
    tailCost (B*S) C D δ ≤ tailCost B C D δ*S := by
  simp only [tailCost,div_eq_mul_inv]
  linarith only [hs,mul_le_mul_of_nonneg_left hs hd]

theorem scalar_nn (hb : 0 ≤ B) (hc : 0 ≤ C) (hj : 0 ≤ J) :
    0 ≤ scalarCost B C J := by simp only [scalarCost]; positivity

theorem scalar_growth {U₀ : ℝ} (hc : 0 ≤ C) (hj : 0 ≤ J) (hs : 1 ≤ S)
    (hu : 0 ≤ U₀) (hx : U₀ ≤ B*S^2) :
    scalarCost U₀ C J * S^6 ≤ scalarCost B C J * S^10 := by
  let v := 16*(1+C)
  let c := 4*(16+v)*(3*(16+v))+4*(3*v+16*J)*v+4*v*(3*v+16*J)
  have hn : 0 ≤ c := by unfold c v;positivity
  have ht : 1 ≤ S^2 := one_le_pow₀ hs
  have h₀ : 16+U₀ ≤ (16+B)*S^2 := by linarith only [ht,hx]
  have h₁ : 12*(16+U₀)^2 ≤ 12*(16+B)^2*S^4 := by
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₀ 2)
      (by norm_num : (0:ℝ) ≤ 12)).trans_eq (by ring)
  have he (x : ℝ) : scalarCost x C J = 12*(16+x)^2+c := by
    unfold c v scalarCost;ring
  rw [he,he,show S^10=S^4*S^6 by ring,← mul_assoc,add_mul _ _ (S^4)]
  exact mul_le_mul_of_nonneg_right (add_le_add h₁
    (le_mul_of_one_le_right hn (one_le_pow₀ hs))) (by positivity)

theorem row_budget (C κ : ℝ) (hk : 0 < K) :
    ∀ᶠ S : ℝ in atTop, ∀ {N A : ℝ}, 1 ≤ N → S ≤ 2*N →
      12*(C*A^2)^2*row (readRadius S) κ ^ 3 ≤ (N^(1/100:ℝ)*A^2/K)^2 := by
  filter_upwards [read_row_final (C*K) κ] with S hh
  intro N A hn hu
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hk)
  rw [← mul_pow _ K,div_mul_cancel₀ _ hk.ne']
  refine (le_trans (le_of_eq (by ring)) (hh (A:=A) hn hu)).trans ?_
  linarith only [sq_nonneg (N^(1/100:ℝ)*A^2)]
end Touch

end Residual
end Critical.Trajectory.FirstContact.Outer

