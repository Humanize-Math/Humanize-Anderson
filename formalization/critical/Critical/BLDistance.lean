import Critical.Metric
import Critical.RealAxis
import Critical.GaussianShift
import Critical.Uniqueness

/-!
Comparison in the opposite direction to `integral_BL_le_three_lp`.
A cone of height and radius ε tests the mass of each measurable set.
The resulting square-root loss applies only to the two approximation
errors. The central translation is already controlled in LP distance.
-/

noncomputable section
namespace Critical.RealAxis
open MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {μ ν : Measure X} {r : ℝ}

theorem BLBound.nonneg (h : BLBound μ ν r) : 0 ≤ r := by
  have hh := h (fun _ => 0) continuous_const (fun _ => by norm_num) (fun _ _ => by
    rw [sub_self, abs_zero]; exact dist_nonneg)
  simpa using hh

theorem BLBound.symm (h : BLBound μ ν r) : BLBound ν μ r := by
  intro f hf hb hl
  rw [abs_sub_comm]
  exact h f hf hb hl

variable [BorelSpace X] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

private theorem cone (h : BLBound μ ν r) {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1)
    {B : Set X} (hm : MeasurableSet B) (hne : B.Nonempty) :
    μ.real B * ε ≤ ν.real (thickening ε B) * ε + r := by
  let f := fun x => max (ε - infDist x B) 0
  have hp (x) : 0 ≤ f x := le_max_right _ _
  have hb (x) : f x ≤ ε :=
    max_le (sub_le_self _ infDist_nonneg) he.le
  have hc : Continuous f :=
    (continuous_const.sub (lipschitz_infDist_pt B).continuous).max continuous_const
  have hl (x y) : f x ≤ f y + dist x y := by
    refine max_le ?_ (add_nonneg (hp y) dist_nonneg)
    have hh : ε - infDist y B ≤ f y := le_max_left _ _
    have hi : infDist y B ≤ infDist x B + dist y x := infDist_le_infDist_add_dist
    rw [dist_comm y] at hi
    linarith only [hh, hi]
  have hi (ρ : Measure X) [IsProbabilityMeasure ρ] : Integrable f ρ := by
    refine (integrable_const ε).mono' hc.aestronglyMeasurable (.of_forall fun x => ?_)
    exact (Real.norm_of_nonneg (hp x)).le.trans (hb x)
  have ht := h f hc (fun x => (abs_of_nonneg (hp x)).le.trans ((hb x).trans he'))
    (fun x y => abs_le.mpr ⟨by linarith only [hl y x, dist_comm x y],
      by linarith only [hl x y]⟩)
  have h₁ : μ.real B * ε ≤ ∫ x, f x ∂μ := by
    rw [← smul_eq_mul, ← integral_indicator_const _ hm]
    apply integral_mono ((integrable_const ε).indicator hm) (hi μ)
    intro x
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx]
      exact le_max_of_le_left (by rw [infDist_zero_of_mem hx, sub_zero])
    · rw [indicator_of_not_mem hx]
      exact hp x
  have h₂ : (∫ x, f x ∂ν) ≤ ν.real (thickening ε B) * ε := by
    have hm' : MeasurableSet (thickening ε B) := isOpen_thickening.measurableSet
    rw [← smul_eq_mul, ← integral_indicator_const _ hm']
    apply integral_mono (hi ν) ((integrable_const ε).indicator hm')
    intro x
    by_cases hx : x ∈ thickening ε B
    · rw [indicator_of_mem hx]
      exact hb x
    · rw [indicator_of_not_mem hx]
      have hε := le_of_not_gt (mt (mem_thickening_iff_infDist_lt hne).mpr hx)
      exact max_le (sub_nonpos.mpr hε) le_rfl
  linarith only [h₁,h₂,(abs_le.mp ht).2]

/-- A normalized bounded-Lipschitz error r gives LP error at most √r,
including r = 0 and large errors. -/
theorem BLBound.lp (h : BLBound μ ν r) : levyProkhorovDist μ ν ≤ Real.sqrt r := by
  apply levyProkhorovDist_le_of_forall_le _ _ (Real.sqrt_nonneg _)
  intro ε B hε hm
  have he := (Real.sqrt_nonneg _).trans_lt hε
  rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _)
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩),
    ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal he.le]
  change μ.real B ≤ ν.real (thickening ε B) + ε
  rcases le_total 1 ε with hlarge | hsmall
  · exact measureReal_le_one.trans (hlarge.trans (le_add_of_nonneg_left measureReal_nonneg))
  rcases B.eq_empty_or_nonempty with hb | hb
  · subst B
    rw [measureReal_empty]
    exact add_nonneg measureReal_nonneg he.le
  apply le_of_mul_le_mul_right _ he
  have hs : r ≤ ε ^ 2 := (Real.sq_sqrt h.nonneg).symm.le.trans
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) hε.le 2)
  rw [add_mul, ← sq ε]
  exact (cone h he hsmall hm hb).trans (add_le_add le_rfl hs)

/-- In particular, the rate in the real-axis return loses a factor
of two in the exponent. -/
theorem BLBound.lp_exp {A t : ℝ}
    (h : BLBound μ ν (A * Real.exp (-t/2))) :
    levyProkhorovDist μ ν ≤ Real.sqrt A * Real.exp (-t/4) := by
  have hA := nonneg_of_mul_nonneg_left h.nonneg (Real.exp_pos _)
  have he : Real.exp (-t/2) = Real.exp (-t/4) ^ 2 := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  refine h.lp.trans_eq ?_
  rw [Real.sqrt_mul hA, he, Real.sqrt_sq (Real.exp_pos _).le]

theorem BLBound.scaled [SeparableSpace X] {P Q : ProbabilityMeasure X}
    (h : BLBound (P : Measure X) (Q : Measure X) r) :
    dist (ScaledLP.homeo.symm P) (ScaledLP.homeo.symm Q) ≤ 3 * Real.sqrt r := by
  rw [ScaledLP.lp]
  exact mul_le_mul_of_nonneg_left h.lp (by norm_num)

/-- A single step with the normalization used for the law metric. -/
theorem BLBound.step [SeparableSpace X] {P Q : ProbabilityMeasure X} {A t : ℝ}
    (h : BLBound (P : Measure X) (Q : Measure X) (A * Real.exp (-t/2))) :
    dist (ScaledLP.homeo.symm P) (ScaledLP.homeo.symm Q) ≤
      3 * Real.sqrt A * Real.exp (-t/4) := by
  rw [ScaledLP.lp, mul_assoc]
  exact mul_le_mul_of_nonneg_left h.lp_exp (by norm_num)

/-- A scaled LP triangle for arbitrary test spaces. The middle term
is linear in the LP cost, as needed for a Gaussian translation. -/
theorem BLBound.scaled_triangle [SeparableSpace X]
    {P Q U V : ProbabilityMeasure X} {s : ℝ}
    (h₁ : BLBound (P : Measure X) (U : Measure X) r)
    (h₂ : BLBound (Q : Measure X) (V : Measure X) s) :
    dist (ScaledLP.homeo.symm P) (ScaledLP.homeo.symm Q) ≤
      3 * (Real.sqrt r + Real.sqrt s) +
        3 * levyProkhorovDist (U : Measure X) (V : Measure X) := by
  rw [ScaledLP.lp]
  have h₃ := levyProkhorovDist_triangle (P : Measure X) (U : Measure X) (Q : Measure X)
  have h₄ := levyProkhorovDist_triangle (U : Measure X) (V : Measure X) (Q : Measure X)
  linarith only [h₃,h₄,h₁.lp,h₂.symm.lp]

/-- Two returns to the real axis at a common scale followed by
comparison of the intermediate laws. -/
theorem BLBound.scaled_exp [SeparableSpace X]
    {P Q U V : ProbabilityMeasure X} {A t : ℝ}
    (h₁ : BLBound (P : Measure X) (U : Measure X) (A * Real.exp (-t/2)))
    (h₂ : BLBound (Q : Measure X) (V : Measure X) (A * Real.exp (-t/2))) :
    dist (ScaledLP.homeo.symm P) (ScaledLP.homeo.symm Q) ≤
      6 * Real.sqrt A * Real.exp (-t/4) +
        3 * levyProkhorovDist (U : Measure X) (V : Measure X) := by
  rw [ScaledLP.lp]
  have h₃ := levyProkhorovDist_triangle (P : Measure X) (U : Measure X) (Q : Measure X)
  have h₄ := levyProkhorovDist_triangle (U : Measure X) (V : Measure X) (Q : Measure X)
  linarith only [h₃,h₄,h₁.lp_exp,h₂.symm.lp_exp]

section Physical
open PAM4D FixedMass GaussianShift
open scoped FixedMass
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
variable {Ω : Type*} [MeasurableSpace Ω] {p : ProbabilityMeasure Ω}
    {φ : UnitTorusMollifier} {W : WhiteNoiseLaw (volume : Measure UnitTorus) (p : Measure Ω)}
    {P Q : Law} {A t c δ : ℝ} {i : Cutoff}

/-- Only the approximation error is square-rooted. The physical mass
shift enters through the first power of |δ|. -/
theorem BLBound.physical
    (h₁ : BLBound (P : Measure Fourier) (physicalLaw φ W i (c+δ) : Measure Fourier)
      (A * Real.exp (-t/2)))
    (h₂ : BLBound (Q : Measure Fourier) (physicalLaw φ W i c : Measure Fourier)
      (A * Real.exp (-t/2))) :
    dist (ScaledLP.homeo.symm P) (ScaledLP.homeo.symm Q) ≤
      6 * Real.sqrt A * Real.exp (-t/4) +
      6 * peak * |δ / coupling i.strength i.ε| := by
  have hh := h₁.scaled_exp h₂
  linarith only [hh, physical_lp φ W i c δ]

/-- Supply the translated-law estimate to the finite-path comparison
directly from two bounded Lipschitz estimates and the mass reading. -/
theorem BLBound.translation {N C α e V : ℝ}
    (h₁ : BLBound (P : Measure Fourier) (physicalLaw φ W i (c+δ) : Measure Fourier)
      (A * Real.exp (-t/2)))
    (h₂ : BLBound (Q : Measure Fourier) (physicalLaw φ W i c : Measure Fourier)
      (A * Real.exp (-t/2)))
    (hscale : 12*peak ≤ C*N^(1/2:ℝ)*coupling i.strength i.ε)
    (hr : Lifts.Reading α e (N^(1/4:ℝ)*δ) V)
    (he : 6 * Real.sqrt A * Real.exp (-t/4) ≤ e) :
    Lifts.Translation N C α e V (dist (ScaledLP.homeo.symm P) (ScaledLP.homeo.symm Q)) :=
  physical_translation φ W (c := c) i hscale hr
    ((h₁.scaled_exp h₂).trans (add_le_add he le_rfl))

end Physical


end Critical.RealAxis
