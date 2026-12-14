import FixedMass.MeanRemainder
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-! The exponential clock factor retains bounded integrated mass across
all consecutive stages, regardless of how many screening jumps occur. -/

open Filter MeasureTheory Set
open scoped ENNReal Interval

noncomputable section
namespace FixedMass

theorem lintegral_Ioc_clock_exp_le {a b T c D : ℝ} (hab : a ≤ b) (hbT : b ≤ T)
    (hc : 0 < c) (hD : 0 ≤ D) :
    (∫⁻ s in Ioc a b, ENNReal.ofReal (D*Real.exp (-c*(T-s)))) ≤ ENNReal.ofReal (D/c) := by
  let F (s : ℝ) := D*Real.exp (-c*(T-s))
  have hF : Continuous F := continuous_const.mul (Real.continuous_exp.comp
    (continuous_const.mul (continuous_const.sub continuous_id)))
  have hNonneg : 0 ≤ᵐ[volume.restrict (Ioc a b)] F :=
    .of_forall fun s ↦ mul_nonneg hD (Real.exp_pos _).le
  have hI : IntegrableOn F (Ioc a b) := (hF.intervalIntegrable a b).1
  rw [← ofReal_integral_eq_lintegral_ofReal hI hNonneg,← intervalIntegral.integral_of_le hab]
  apply ENNReal.ofReal_le_ofReal
  have hDeriv (s : ℝ) : HasDerivAt (fun u ↦ (D/c)*Real.exp (-c*(T-u))) (F s) s := by
    have hg := ((((hasDerivAt_const s T).sub (hasDerivAt_id s)).const_mul (-c)).exp).const_mul (D/c)
    convert hg using 1
    dsimp only [F,id_eq]
    field_simp [hc.ne']
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hDeriv s)
    (hF.intervalIntegrable a b)]
  refine (sub_le_self _ (mul_nonneg (div_nonneg hD hc.le) (Real.exp_pos _).le)).trans ?_
  exact mul_le_of_le_one_right (div_nonneg hD hc.le) (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (sub_nonneg.mpr hbT)))

theorem sum_lintegral_Ioc_clock {f : ℝ → ℝ≥0∞} (t : ℕ → ℝ) (ht : Monotone t) (n : ℕ) :
    (∑ j ∈ Finset.range n, ∫⁻ s in Ioc (t j) (t (j+1)), f s) =
      ∫⁻ s in Ioc (t 0) (t n), f s := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,← lintegral_union measurableSet_Ioc Ioc_disjoint_Ioc_same,
      Ioc_union_Ioc_eq_Ioc (ht (Nat.zero_le n)) (ht (Nat.le_succ n))]

theorem sum_lintegral_Ioc_clock_exp_le (t : ℕ → ℝ) (ht : Monotone t) (n : ℕ)
    {T c D : ℝ} (hT : t n ≤ T) (hc : 0 < c) (hD : 0 ≤ D) :
    (∑ j ∈ Finset.range n, ∫⁻ s in Ioc (t j) (t (j+1)), ENNReal.ofReal (D*Real.exp (-c*(T-s)))) ≤
      ENNReal.ofReal (D/c) := by
  rw [sum_lintegral_Ioc_clock t ht]
  exact lintegral_Ioc_clock_exp_le (ht (Nat.zero_le n)) hT hc hD

end FixedMass

