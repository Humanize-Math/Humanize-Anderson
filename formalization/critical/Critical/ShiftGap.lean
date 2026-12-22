import Critical.SpectralModel
import Critical.RealAxis
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Resolvent norm away from the shifted spectrum

Use the full orthonormal eigenbasis to control the original damped
resolvent at all imaginary shifts. The exception is just the clipping
event together with the counting union for the constant Gaussian shift.
-/

noncomputable section
namespace Critical
open PAM4D FixedMass MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace FixedMass

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 600000

variable {Z : Type*} [MeasurableSpace Z] {ν : Law} {B ξ a N : ℝ}

namespace SpectralModel

private theorem parseval_sq (v : SpectralBasis) (f : UnitTorusL2) :
    (∑' i : ℕ, ‖⟪v i,f⟫_ℂ‖^2) = ‖f‖^2 := by
  have hp := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (v.repr f)
  simpa [Real.rpow_two,HilbertBasis.repr_apply_apply] using hp.symm

/-- A bound on the eigenvalues controls the full operator norm. Apply
Parseval to the adjoint so only the action on basis vectors is needed. -/
theorem norm_of_diagonal (v : SpectralBasis) (R : UnitTorusOperator) (z : ℕ → ℂ)
    {M : ℝ} (hM : 0 ≤ M) (h : ∀ i, R (v i) = z i • v i)
    (hz : ∀ i, ‖z i‖ ≤ M) : ‖R‖ ≤ M := by
  rw [← ContinuousLinearMap.adjoint.norm_map R]
  apply ContinuousLinearMap.opNorm_le_bound _ hM
  intro f
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg _))).mp
  rw [mul_pow, ← parseval_sq v, ← parseval_sq v f, ← tsum_mul_left]
  refine (v.orthonormal.inner_products_summable _).tsum_le_tsum (fun i => ?_)
    ((v.orthonormal.inner_products_summable _).mul_left _)
  rw [ContinuousLinearMap.adjoint_inner_right,h,inner_smul_left,norm_mul,
    Complex.norm_conj,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hz i) 2) (sq_nonneg _)

variable (d : SpectralModel Z ν N)

/-- The resolvent bound holds for every imaginary part, including zero. -/
theorem shift_gap (x : Z × ℝ) {t : ℝ} (h : ∀ i, Real.exp (-t) ≤ |d.eigen x i|)
    (σ : ℝ) (R : UnitTorusOperator)
    (hR : IsDomainInverse (RealAxis.damp (d.A x) (Complex.I * (σ : ℂ))) R) :
    ‖R‖ ≤ Real.exp t := by
  let z (i : ℕ) := (d.eigen x i : ℂ) - Complex.I * (σ : ℂ)
  have hz (i : ℕ) : Real.exp (-t) ≤ ‖z i‖ := by
    refine (h i).trans ?_
    simpa [z] using Complex.abs_re_le_norm (z i)
  apply norm_of_diagonal (d.v x.1) R (fun i => (z i)⁻¹) (Real.exp_pos _).le
  · intro i
    have hn : z i ≠ 0 := norm_pos_iff.mp ((Real.exp_pos _).trans_le (hz i))
    have hi := hR.inverse_apply ⟨d.v x.1 i,d.mem x.1 i⟩
    change R (d.A x ⟨d.v x.1 i,d.mem x.1 i⟩ -
      (Complex.I * (σ : ℂ)) • d.v x.1 i) = d.v x.1 i at hi
    rw [d.eig, ← sub_smul, map_smul] at hi
    exact (eq_inv_smul_iff₀ hn).mpr hi
  · intro i
    rw [norm_inv]
    simpa only [one_div, Real.exp_neg, inv_inv] using
      one_div_le_one_div_of_le (Real.exp_pos _) (hz i)

theorem real_on_gap (x : Z × ℝ) (hx : x ∉ d.clip)
    {t : ℝ} (h : ∀ i, Real.exp (-t) ≤ |d.eigen x i|)
    (R : UnitTorusOperator) (hR : IsDomainInverse (d.A x) R) :
    d.X x = kernel16 R := by
  obtain ⟨S,hS,he⟩ := d.inverse x hx (fun i =>
    abs_pos.mp ((Real.exp_pos _).trans_le (h i)))
  exact he.trans (congrArg kernel16 (hS.unique hR))

end SpectralModel

namespace Interpolated
variable (d : Interpolated Z ν B ξ a N)

def bad : Set (Z × ℝ) := d.clip ∪ ⋃ n, d.near n

/-- Taking a measurable hull costs no probability. The clipping set
itself need not have been specified by a measurable predicate. -/
def excluded : Set (Z × ℝ) :=
  toMeasurable (normalProduct d.p : Measure (Z × ℝ)) d.bad

theorem excluded_measurable : MeasurableSet d.excluded :=
  measurableSet_toMeasurable _ _

theorem good_spectrum {x : Z × ℝ} (hx : x ∉ d.excluded) :
    x ∉ d.clip ∧ ∀ i, Real.exp (-(ξ*N)) ≤ |d.eigen x i| := by
  have h : x ∉ d.bad := fun hh => hx (subset_toMeasurable _ _ hh)
  refine ⟨fun h' => h (Or.inl h'), fun i => ?_⟩
  rw [← neg_mul]
  by_contra! hi
  exact h (Or.inr (Set.mem_iUnion.mpr
    ⟨i+1, i, Finset.mem_range.mpr (Nat.lt_succ_self _), hi.le⟩))

/-- The probability exponent can be chosen independently of the exponent
used to state the Hilbert--Schmidt estimate. -/
theorem bad_prob_rate {r : ℝ} (hsmall : 5*d.β+r ≤ ξ)
    (hc : (normalProduct d.p : Measure (Z × ℝ)).real d.clip ≤ d.C * Real.exp (-r*N)) :
    (normalProduct d.p : Measure (Z × ℝ)).real d.bad ≤ B * Real.exp (-r*N) := by
  let μ : Measure (Z × ℝ) := normalProduct d.p
  obtain ⟨hC,_,hg,_,hN,_⟩ := d.pos
  have hW := Wegner.constant_pos
  have hv : 0 ≤ ∫ x, d.tr x ∂μ := by
    exact integral_nonneg (fun x => by simpa using d.projects x ∅)
  have hs : Real.exp (-ξ*N)/d.g * (∫ x, d.tr x ∂μ) ≤ d.C * Real.exp (-r*N) := by
    rw [div_eq_mul_inv]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left d.amplitude (Real.exp_pos _).le)
      d.stages.bound hv (by positivity)).trans ?_
    calc
      _ = d.C * (Real.exp (-ξ*N) * Real.exp (d.β*N) * Real.exp (4*d.β*N)) := by ring
      _ ≤ _ := by
        rw [← Real.exp_add, ← Real.exp_add]
        exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right hsmall hN])) hC
  have hn : μ.real (⋃ n, d.near n) ≤
      2*Wegner.constant*(d.C * Real.exp (-r*N)) + d.C * Real.exp (-r*N) := by
    refine d.wegner.trans ?_
    rw [mul_assoc (2 * Wegner.constant)]
    exact add_le_add (mul_le_mul_of_nonneg_left hs (by positivity)) hc
  refine (measureReal_union_le _ _).trans ((add_le_add hc hn).trans ?_)
  linarith only [mul_le_mul_of_nonneg_right d.size.2 (Real.exp_pos (-r*N)).le,
    mul_nonneg hC (Real.exp_pos (-r*N)).le]

theorem bad_prob : (normalProduct d.p : Measure (Z × ℝ)).real d.bad ≤
    B * Real.exp (-a*N) := d.bad_prob_rate d.small d.clipping

theorem excluded_rare (h : ξ/2 ≤ a) :
    (normalProduct d.p : Measure (Z × ℝ)).real d.excluded ≤ B * Real.exp (-(ξ*N)/2) := by
  have hN := d.pos.2.2.2.2.1
  have hC := d.pos.1
  have hB : 0 ≤ B := le_trans (by positivity) d.size.1
  rw [excluded, Measure.real, measure_toMeasurable]
  refine d.bad_prob.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hB)
  linarith only [mul_le_mul_of_nonneg_right h hN]

end Interpolated
end Critical
