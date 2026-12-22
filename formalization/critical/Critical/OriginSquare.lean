import Critical.OriginFifteen

/-! Quadratic mean of the third-order return and its difference
at two cutoffs, with the same heat time and frequency truncation. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 290000
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {i j : Cutoff}
local notation "μ" => (P : Measure Ω)
open TwoLoop.Return

variable {Q : KineticMatrix} {τ g q : ℝ}
open Ward
open Wick


namespace Wick
local notation "Freq" => (Fin 4 → ℤ)
variable {Y : Type*} {s : Finset Y} {h L M D : ℝ} {w : Freq → ℝ}


theorem difference_gram {J : Type*} (s : Finset J) (b : J → ℝ) (F G : J → Ω → ℂ)
    {B : ℝ} (hf : ∀ p, Integrable (gram F p) μ) (hg : ∀ p, Integrable (gram G p) μ)
    (hb : ∀ l, |b l| ≤ B)
    (h : Cost (s ×ˢ s) (fun v => kernel F μ v - kernel G μ v) D) :
    |(∫ x, ‖series s b F x‖^2 ∂μ) - (∫ x, ‖series s b G x‖^2 ∂μ)| ≤ B^2*D := by
  rw [(gram_int s b F hf).2,(gram_int s b G hg).2,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left h (sq_nonneg B)))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [← mul_sub,← Complex.sub_re,abs_mul,abs_mul,sq]
  exact mul_le_mul (mul_le_mul (hb _) (hb _) (abs_nonneg _) ((abs_nonneg _).trans (hb p.1)))
    (Complex.abs_re_le_norm _) (abs_nonneg _) (mul_self_nonneg _)

variable (W)
    (p : Envelope φ i j h M w) (ht : 0 < τ) (hQ : matrixCube Q (1/8))
    (r : Finset Freq)

def thirdSquare (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (i : Cutoff) (Q : KineticMatrix) (τ : ℝ) (s : Finset Freq) :=
  ∫ x, ‖cubicSum φ W i Q τ s x‖^2 ∂μ

include p ht hQ
theorem third_step (hh : h ≠ 0) :
    |thirdSquare φ W i Q τ r - thirdSquare φ W j Q τ r| ≤
      τ^4 * (15*((2+M)*|h|)*(∑' k, w k)^2) := by
  have he (t : Cutoff) : kernel (triple φ W t) μ =
      (fun p => wick6 φ W t (a p) (b p) (c p) (d p) (e p) (f p)) := by
    funext y
    rw [kernel,triple_gram]
    exact sixth φ W t _ _ _ _ _ _
  have hg (k : Freq) : |greenAt Q τ k| ≤ τ := by
    have hh : 0 < matrixSymbol Q k := (matrixHeat Q hQ).pos k
    rw [greenAt,abs_of_pos (cutoffGreenSymbol_pos ht hh)]
    exact cutoffGreenSymbol_le_time hh
  have hw (v : Freq × Freq) : |cubicWeight Q τ v| ≤ τ^2 := by
    rw [cubicWeight,abs_mul,sq]
    exact mul_le_mul (hg _) (hg _) (abs_nonneg _) ht.le
  rw [show τ^4 = (τ^2)^2 by ring]
  refine difference_gram (r ×ˢ r) _ _ _ (triple_integrable φ W i) (triple_integrable φ W j) hw ?_
  rw [he i,he j]
  exact sixth_difference W p hh _

theorem third_size :
    |thirdSquare φ W i Q τ r| ≤ 15*τ^4*(∑' k, w k)^2 := by
  have hs := Summable.of_nonneg_of_le (covariance_nn _ _) p.first p.regular
  have hb := (cubic_bound φ W i ht hQ hs r).2
  rw [thirdSquare,abs_of_nonneg (integral_nonneg (fun _ => sq_nonneg _))]
  exact hb.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (tsum_nonneg (covariance_nn _ _)) (hasSum_le p.first hs.hasSum p.regular.hasSum) 2)
      (by positivity))

end Wick

end Critical.Trajectory.FirstContact.Outer
