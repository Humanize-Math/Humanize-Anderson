import Critical.ShortLocalTail

/-! The gap between the two spatial supports absorbs all costs of
the finite products, also for the largest allowed second radius. -/
noncomputable section
namespace Critical.ShortTest.ShortAt.Locality
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Alarm Filter HeatVectors
open Trajectory.FirstContact Decay RealAxis.HeatSymbol Shield.Alarm.Mass
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 475000

variable {l : C(UnitTorus,ℝ)} {S T : UnitTorusOperator} {δ κ w M N K c B : ℝ}


theorem gap_exp (hk : 0 < κ) (hn : 1 ≤ N) (hn' : 3*(1+2*Real.pi) ≤ N)
    (hn'' : 30/κ ≤ N) (hm : 1 ≤ M) (hM : M ≤ N) (hw : 0 < w) :
    Real.exp (-largePrice κ N w (M*w)) *
      (Real.exp N^9 * Real.exp (smallPrice κ N w (M*w))) ≤ Real.exp (-(N^2)) := by
  have hp := zero_lt_one.trans_le hn
  have hmp := zero_lt_one.trans_le hm
  have h₀ : M ≤ N^3 := hM.trans (le_self_pow₀ hn (by decide : (3:ℕ) ≠ 0))
  have h₁ : M+2*Real.pi*N^3 ≤ N^4/3 := by
    linarith only [h₀,mul_le_mul_of_nonneg_right hn' (by positivity : 0 ≤ N^3)]
  have h₂ : (N^2+9*N)*M ≤ 10*N^3 := by
    have h : N ≤ N^2 := le_self_pow₀ hn (by decide : (2:ℕ) ≠ 0)
    linarith only [mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ N^2+9*N),
      mul_le_mul_of_nonneg_right h hp.le]
  have h₃ : (N^2+9*N)*M ≤ κ*(N^4/3) := by
    linarith only [h₂,mul_le_mul_of_nonneg_right ((div_le_iff₀ hk).mp hn'')
      (by positivity : 0 ≤ N^3)]
  have h₄ : (N^2+9*N)*M ≤ κ*(2*N^4/3) - κ*(M+2*Real.pi*N^3) := by
    linarith only [h₃,mul_le_mul_of_nonneg_left h₁ hk.le]
  have hs : smallPrice κ N w (M*w) = κ*(M+2*Real.pi*N^3)/M := by
    unfold smallPrice; field_simp; ring
  have hl : largePrice κ N w (M*w) = κ*(2*N^4/3)/M := by
    unfold largePrice; field_simp; ring
  rw [← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add,hs,hl,Real.exp_le_exp]
  push_cast
  linarith only [(le_div_iff₀ hmp).mpr h₄,sub_div (κ*(2*N^4/3)) (κ*(M+2*Real.pi*N^3)) M]

theorem exp_dominates (C : ℝ) (n : ℕ) :
    ∀ᶠ N in atTop, C*N^n ≤ Real.exp N := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n:ℝ) 1 zero_lt_one).const_mul C
  filter_upwards [h.eventually (ge_mem_nhds (by rw [mul_zero]; exact zero_lt_one))] with N hn
  change C * (N^(n:ℝ)*Real.exp (-1*N)) ≤ 1 at hn
  rw [Real.rpow_natCast,neg_one_mul,Real.exp_neg,← mul_assoc,← div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _),one_mul] at hn
  exact hn

theorem exp_outside (hk : 0 < K) :
    ∀ᶠ N in atTop, Real.exp (-(N^2)) ≤ outside N K := by
  filter_upwards [eventually_ge_atTop (1:ℝ), exp_dominates (8*K) 3] with N hn h
  have hp := zero_lt_one.trans_le hn
  let M := N^(1/50:ℝ)
  have hm : 1 ≤ M := Real.one_le_rpow hn (by norm_num)
  have hM : M ≤ N := (Real.rpow_le_rpow_of_exponent_le hn
    (by norm_num : (1:ℝ)/50 ≤ 1)).trans_eq (Real.rpow_one _)
  have h₀ : 4*(K*(1+M^2))*M ≤ 8*K*N^3 := by
    have hh := pow_le_pow_left₀ (zero_le_one.trans hm) hM 2
    have h₁ : 1+M^2 ≤ 2*N^2 := by linarith only [one_le_pow₀ hn (n := 2),hh]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h₁ hk.le) (by norm_num : (0:ℝ) ≤ 4)) hM
        (zero_le_one.trans hm) (by positivity)).trans_eq ?_
    ring
  have h₁ : 4*(K*(1+M^2))*M ≤ Real.exp (N^2) :=
    h₀.trans (h.trans (Real.exp_le_exp.mpr (le_self_pow₀ hn (by decide : (2:ℕ) ≠ 0))))
  rw [outside,Real.exp_neg,show (-1:ℝ)/50 = -(1/50) by ring,Real.rpow_neg hp.le,
    le_div_iff₀ (by positivity),← one_div M,le_div_iff₀ (zero_lt_one.trans_le hm),
    mul_assoc,← div_eq_inv_mul,div_le_iff₀ (Real.exp_pos _),one_mul]
  exact h₁

end Critical.ShortTest.ShortAt.Locality
