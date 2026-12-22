import PaperAlignment.CommonPhiLoss

/-! A second-moment estimate from the coordinate Laplace transforms.
No diagonalization of the periodic lattice is used. -/
noncomputable section
namespace Critical.Shield.Prescribed.Phi
open PAM4D FixedMass MeasureTheory Modes Seed Filter Set Topology
open ProbabilityTheory
open scoped FixedMass NNReal InnerProductSpace ComplexConjugate
local instance commonPhiMomentFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 800000

local notation "X" => Coordinates 4
variable {G : KineticMatrix} {hG : matrixCube G (1/8)} {σ t n : ℝ}

private theorem exp_pair (x : ℝ) :
    x^2 ≤ Real.exp x + Real.exp (-x) - 2 := by
  have hh : (x/2)^2 ≤ Real.sinh (x/2)^2 := by
    rcases le_total 0 (x/2) with h|h
    · exact pow_le_pow_left₀ h (Real.self_le_sinh_iff.mpr h) 2
    simpa only [Real.sinh_neg,neg_sq] using
      pow_le_pow_left₀ (neg_nonneg.mpr h) (Real.self_le_sinh_iff.mpr (neg_nonneg.mpr h)) 2
  have he := Real.cosh_two_mul (x/2)
  rw [show 2*(x/2)=x by ring,Real.cosh_sq,Real.cosh_eq] at he
  linarith only [he,hh]

namespace Basis
variable (b : Basis G) (hσ : 0 < σ)

theorem second (hG : matrixCube G (1/8)) (j : Fin 4) :
    Integrable (fun x : X => (x j)^2) (b.law hσ) ∧
    (∫ x, (x j)^2 ∂b.law hσ) ≤ 4*σ := by
  let u := 1/(2*Real.sqrt σ)
  let μ := b.law hσ
  let Y (a : ℝ) (x : X) := Real.exp (a*x j)
  have he (a : ℝ) : (∫ x, Y a x ∂μ) = Real.exp (σ*a^2*G j j) := b.laplace hσ j a
  have hi (a : ℝ) : Integrable (Y a) μ := by
    by_contra hn
    have := he a
    rw [integral_undef hn] at this
    exact (Real.exp_pos _).ne this
  have hu : 4*σ*u^2 = 1 := by
    unfold u
    rw [div_pow,mul_pow,Real.sq_sqrt hσ.le]
    rw [one_pow,show (2:ℝ)^2=4 by norm_num,mul_one_div,div_self (by positivity)]
  let F (x : X) := 4*σ*(Y u x + Y (-u) x - 2)
  have hF : Integrable F μ := (((hi u).add (hi (-u))).sub (integrable_const _)).const_mul _
  have hl (x : X) : (x j)^2 ≤ F x := by
    unfold F Y
    rw [neg_mul]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (exp_pair (u*x j)) (by positivity))
    rw [mul_pow,← mul_assoc,hu,one_mul]
  have hI : Integrable (fun x : X => (x j)^2) μ := by
    refine hF.mono' (show Continuous (fun x : X => (x j)^2) by fun_prop).aestronglyMeasurable
      (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hl _
  refine ⟨hI,(integral_mono hI hF hl).trans ?_⟩
  have ha := (abs_le.mp (hG j j)).2
  rw [Matrix.one_apply_eq] at ha
  have hb : Real.exp (σ*u^2*G j j) ≤ 3/2 := by
    refine (Real.exp_le_exp.mpr (show σ*u^2*G j j ≤ 9/32 by
      rw [show σ*u^2 = 1/4 by linarith only [hu]]
      linarith only [ha])).trans ?_
    exact (Real.exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 9/32)
      (by norm_num)).trans (by norm_num)
  unfold F
  have hi' : Integrable (fun x => Y u x + Y (-u) x) μ := (hi u).add (hi (-u))
  rw [integral_const_mul,integral_sub hi' (integrable_const _),
    integral_add (hi u) (hi (-u)),he,he,neg_sq,integral_const,show μ.real univ = 1 by simp,one_smul]
  exact mul_le_of_le_one_right (by positivity) (by linarith only [hb])

#print axioms second
end Basis
end Critical.Shield.Prescribed.Phi
