import FixedMass.IndependentCells
import Mathlib.Probability.Distributions.Gaussian

/-! The Gaussian-coordinate score tails are uniform when its variance
is bounded by the local geometric constants. -/

open Function MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace FixedMass

private theorem gaussCentered_mgf (v : ℝ≥0) (t : ℝ) :
    mgf (fun x : ℝ ↦ x) (gaussianReal 0 v) t = Real.exp ((v : ℝ)*t^2/2) := by
  have h := mgf_gaussianReal (X := id) (p := gaussianReal 0 v)
    (by simp : (gaussianReal 0 v).map id = gaussianReal 0 v) t
  simpa only [id_eq,zero_mul,zero_add] using h

theorem centeredGaussian_hasSubgaussianMGF (v : ℝ≥0) :
    HasSubgaussianMGF (fun x : ℝ ↦ x) v (gaussianReal 0 v) where
  integrable_exp_mul t := by
    by_contra h
    have hM := gaussCentered_mgf v t
    rw [mgf,integral_undef h] at hM
    exact (Real.exp_pos _).ne' hM.symm
  mgf_le t := (gaussCentered_mgf v t).le

theorem measureReal_centeredGaussian_large_coordinate_le {v : ℝ≥0}
    (hv : 0 < (v : ℝ)) {V L : ℝ} (hV : (v : ℝ) ≤ V) (hL : 0 ≤ L) :
    (gaussianReal 0 v).real {t : ℝ | L < |t|} ≤ 2*Real.exp (-(L^2/(2*V))) := by
  have hInc : {t : ℝ | L < |t|} ⊆ {t : ℝ | L ≤ |t|} := by
    intro t ht
    exact le_of_lt (show L < |t| from ht)
  have hMon : (gaussianReal 0 v).real {t : ℝ | L < |t|} ≤
      (gaussianReal 0 v).real {t : ℝ | L ≤ |t|} := measureReal_mono hInc
  refine hMon.trans ((subGaussian_abs_tail (centeredGaussian_hasSubgaussianMGF v) hL).trans ?_)
  apply mul_le_mul_of_nonneg_left ((Real.exp_le_exp).mpr ?_) (by norm_num)
  rw [neg_div]
  exact neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith))

theorem integrable_abs_centeredGaussian (v : ℝ≥0) :
    Integrable (fun t : ℝ ↦ |t|) (gaussianReal 0 v) := by
  have hg := centeredGaussian_hasSubgaussianMGF v
  have hI : Integrable (fun t : ℝ ↦ Real.exp t+Real.exp (-t)) (gaussianReal 0 v) := by
    simpa only [one_mul,neg_mul,Pi.add_apply] using
      (hg.integrable_exp_mul 1).add (hg.integrable_exp_mul (-1))
  apply hI.mono' continuous_abs.aestronglyMeasurable
  exact ae_of_all _ fun t ↦ by
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    refine ((le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1)).trans
      (Real.add_one_le_exp |t|)).trans ?_
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht]
      exact le_add_of_nonneg_right (Real.exp_nonneg _)
    · rw [abs_of_nonpos ht]
      exact le_add_of_nonneg_left (Real.exp_nonneg _)

theorem integral_sq_centeredGaussian_le (v : ℝ≥0) :
    Integrable (fun t : ℝ ↦ t^2) (gaussianReal 0 v) ∧
      (∫ t : ℝ, t^2 ∂gaussianReal 0 v) ≤ 8*Real.exp ((v : ℝ)/2) := by
  have hg := centeredGaussian_hasSubgaussianMGF v
  have h₁ : Integrable (fun t : ℝ ↦ Real.exp t) (gaussianReal 0 v) := by
    simpa only [one_mul] using hg.integrable_exp_mul 1
  have h₂ : Integrable (fun t : ℝ ↦ Real.exp (-t)) (gaussianReal 0 v) := by
    simpa only [neg_mul,one_mul] using hg.integrable_exp_mul (-1)
  have hP (t : ℝ) : t^2 ≤ 4*(Real.exp t+Real.exp (-t)) := by
    have hE := Real.add_one_le_exp (|t|/2)
    have hL : |t| ≤ 2*Real.exp (|t|/2) := by linarith only [hE]
    have hS := pow_le_pow_left₀ (abs_nonneg t) hL 2
    rw [sq_abs,mul_pow,← Real.exp_nat_mul] at hS
    have hK : 2 * (|t|/2) = |t| := by ring
    norm_num only [Nat.cast_ofNat,show (2 : ℝ)^2 = 4 by norm_num] at hS
    rw [hK] at hS
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht] at hS
      exact hS.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.exp_nonneg _)) (by norm_num))
    · rw [abs_of_nonpos ht] at hS
      exact hS.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.exp_nonneg _)) (by norm_num))
  have hI : Integrable (fun t : ℝ ↦ t^2) (gaussianReal 0 v) :=
    ((h₁.add h₂).const_mul 4).mono' (by fun_prop)
      (ae_of_all _ fun t ↦ (Real.norm_of_nonneg (sq_nonneg t)).trans_le (hP t))
  refine ⟨hI,(integral_mono hI ((h₁.add h₂).const_mul 4) hP).trans_eq ?_⟩
  have hM₁ := gaussCentered_mgf v 1
  have hM₂ := gaussCentered_mgf v (-1)
  simp only [mgf,one_mul,one_pow,mul_one] at hM₁
  simp only [mgf,neg_mul,one_mul,neg_sq,one_pow,mul_one] at hM₂
  rw [integral_const_mul]
  change 4*(∫ t : ℝ, Real.exp t+Real.exp (-t) ∂gaussianReal 0 v) = _
  rw [integral_add h₁ h₂,hM₁,hM₂]
  ring

end FixedMass
