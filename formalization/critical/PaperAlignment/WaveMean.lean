import PaperAlignment.WaveClock
import PaperAlignment.WaveAverage
import PaperAlignment.SingleRates

/-! A clipped first moment bound with the actual Fourier probes.
The intermediate inputs are a determinant and a variance, not a
claim that the final parameter is measurable from the kernel. -/
noncomputable section
namespace Critical.Waves
open PAM4D FixedMass MeasureTheory Readout Filter Topology
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000

variable {b q L t : ℝ} {μ : Law} {j k : ℕ}

theorem variance_range (j k : ℕ) (x : Fourier) : 0 < variance j k x ∧ variance j k x ≤ 1 :=
  ⟨variance_pos _ _ _, (estimate_range (by positivity : 0 < (2:ℕ)^k) _).2⟩

theorem density_range (j k : ℕ) (x : Fourier) : 1/2 ≤ density j k x ∧ density j k x ≤ 2 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem constant_lower : 2 ≤ 2*Real.pi^2 := by
  nlinarith [Real.two_le_pi]

theorem empirical_lower (j k : ℕ) (x : Fourier) : 1 ≤ reciprocal j k x := by
  obtain ⟨hv,hv'⟩ := variance_range j k x
  rw [reciprocal,le_div_iff₀ hv,one_mul]
  exact hv'.trans ((by norm_num : (1:ℝ) ≤ 2*(1/2:ℝ)).trans
    (mul_le_mul constant_lower (density_range j k x).1 (by norm_num) (by positivity)))

theorem expectation (μ : Law) (j k : ℕ) (t : ℝ)
    (hL : 1 ≤ L) (hb : 0 < b) (hbl : 1 ≤ L*b)
    (hy : 1 ≤ 2*Real.pi^2*q/b) :
    Single.clipped μ (theta j k) t ≤
      2*(2*Real.pi^2)*L * (∫ x, |density j k x-q| ∂(μ : Measure Fourier)) +
      8*(2*Real.pi^2)*L^2 * (∫ x, |variance j k x-b| ∂(μ : Measure Fourier)) +
      |clock (2*Real.pi^2*q/b)-2*Single.beta j*scale k-t| := by
  let P := (μ : Measure Fourier)
  have ih : Integrable (density j k) P := by
    refine (integrable_const (2:ℝ)).mono' (density_continuous j k).aestronglyMeasurable
      (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (by linarith [(density_range j k x).1] :
      0 ≤ density j k x)]
    exact (density_range j k x).2
  have iv : Integrable (variance j k) P := by
    refine (integrable_const (1:ℝ)).mono' (variance_continuous j k).aestronglyMeasurable
      (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs,abs_of_pos (variance_pos _ _ _)]
    exact (variance_range j k x).2
  let a := 2*Real.pi^2
  let e := |clock (a*q/b)-2*Single.beta j*scale k-t|
  have H := (((ih.sub (integrable_const q)).abs.const_mul (2*a*L)).add
    ((iv.sub (integrable_const b)).abs.const_mul (8*a*L^2))).add (integrable_const e)
  apply le_trans (b := ∫ x, 2*a*L*|density j k x-q|+8*a*L^2*|variance j k x-b|+e ∂P)
  · apply integral_mono_of_nonneg (.of_forall fun _ => le_min zero_le_one (abs_nonneg _)) H
    refine .of_forall fun x => ?_
    have hp : |density j k x| ≤ 2 := by
      rw [abs_of_pos (by linarith [(density_range j k x).1] : 0 < density j k x)]
      exact (density_range _ _ _).2
    exact bound_shifted hL hb hbl (one_le_two.trans constant_lower) hp
      (empirical_lower j k x) hy
  erw [integral_add (((ih.sub (integrable_const q)).abs.const_mul (2*a*L)).add
       ((iv.sub (integrable_const b)).abs.const_mul (8*a*L^2))) (integrable_const e),
      integral_add ((ih.sub (integrable_const q)).abs.const_mul (2*a*L))
        ((iv.sub (integrable_const b)).abs.const_mul (8*a*L^2)),
      integral_const_mul,integral_const_mul,integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
  exact le_rfl

end Critical.Waves
