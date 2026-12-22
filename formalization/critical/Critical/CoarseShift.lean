import Critical.BLDistance

/-!
# Constant Gaussian translation at an aligned kinetic matrix

The coarse matrix G is fixed only along the aligned mass segment. It
can enter the kernel K and the residual law μ arbitrarily. In particular
the cost is uniform as G varies between segments. Only the scalar
mass dependence c - g z is used.
-/

noncomputable section
namespace Critical.CoarseShift
open MeasureTheory ProbabilityTheory GaussianShift Set

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : ProbabilityMeasure Ω) {K : Ω × ℝ → X} (hK : Measurable K)

def source : ProbabilityMeasure (Ω × ℝ) :=
  ⟨(μ : Measure Ω).prod (gaussianReal 0 1), inferInstance⟩

include hK in
private theorem shifted_measurable (h : ℝ) :
    Measurable (fun p : Ω × ℝ => K (p.1,p.2+h)) :=
  hK.comp (measurable_fst.prodMk (measurable_snd.add_const h))

/-- Pushforward of the residual and the shifted standard normal mode. -/
def shifted (h : ℝ) : ProbabilityMeasure X :=
  (source μ).map (shifted_measurable hK h).aemeasurable

theorem test {f : X → ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) (h : ℝ) :
    |(∫ x, f x ∂(shifted μ hK h : Measure X)) -
      ∫ x, f x ∂(shifted μ hK 0 : Measure X)| ≤ 2*peak*|h| := by
  rw [shifted,shifted,ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,
    integral_map (shifted_measurable hK h).aemeasurable hf.aestronglyMeasurable,
    integral_map (shifted_measurable hK 0).aemeasurable hf.aestronglyMeasurable]
  exact independent (μ : Measure Ω) (hf.comp hK) (fun p => hb (K p)) h

section Metric
variable [MetricSpace X] [OpensMeasurableSpace X]

/-- Passing to the pushforward costs no square root in the mass
difference, since indicators are among the allowed tests. -/
theorem lp (h : ℝ) :
    levyProkhorovDist (shifted μ hK h : Measure X) (shifted μ hK 0 : Measure X) ≤
      2*peak*|h| := by
  have hn := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) peak_pos.le) (abs_nonneg h)
  apply levyProkhorovDist_le_of_forall_le _ _ hn
  intro ε B hε hm
  let f := B.indicator (fun _ => (1:ℝ))
  have hb (x : X) : |f x| ≤ 1 := by by_cases hx : x ∈ B <;> simp [f,hx]
  have hu := test μ hK (f := f) (measurable_const.indicator hm) hb h
  unfold f at hu
  rw [integral_indicator_const _ hm,integral_indicator_const _ hm,smul_eq_mul,smul_eq_mul,
    mul_one,mul_one] at hu
  refine le_trans ?_ (add_le_add (measure_mono (μ := (shifted μ hK 0 : Measure X))
    (Metric.self_subset_thickening (hn.trans_lt hε) B)) le_rfl)
  rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _)
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩),
    ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (hn.trans hε.le)]
  exact sub_le_iff_le_add'.mp ((le_abs_self _).trans (hu.trans hε.le))

end Metric

def massKernel (K : Ω × ℝ → X) (g c : ℝ) (p : Ω × ℝ) := K (p.1,c - g*p.2)

include hK in
private theorem measurable_massKernel (g c : ℝ) : Measurable (massKernel K g c) :=
  hK.comp (measurable_fst.prodMk (measurable_const.sub (measurable_const.mul measurable_snd)))

/-- K(ω,a) is the inverse kernel with residual sample ω and scalar
coefficient a, for any common positive definite matrix G. -/
def massLaw (g c : ℝ) : ProbabilityMeasure X :=
  (source μ).map (measurable_massKernel hK g c).aemeasurable

theorem mass_translate {g : ℝ} (hg : g ≠ 0) (c δ : ℝ) :
    massLaw μ hK g (c+δ) = shifted μ (measurable_massKernel hK g c) (- (δ/g)) := by
  have he : massKernel K g (c+δ) = fun p : Ω × ℝ =>
      massKernel K g c (p.1,p.2 + -(δ/g)) := by
    funext p
    simp only [massKernel,mul_add,mul_neg,mul_div_cancel₀ _ hg]
    congr 2
    ring
  apply Subtype.ext
  change (source μ : Measure (Ω × ℝ)).map (massKernel K g (c+δ)) =
    (source μ : Measure (Ω × ℝ)).map (fun p => massKernel K g c (p.1,p.2 + -(δ/g)))
  rw [he]

theorem mass_lp [MetricSpace X] [OpensMeasurableSpace X] {g : ℝ} (hg : g ≠ 0) (c δ : ℝ) :
    levyProkhorovDist (massLaw μ hK g (c+δ) : Measure X) (massLaw μ hK g c : Measure X) ≤
      2*peak*|δ/g| := by
  have hu := lp μ (measurable_massKernel hK g c) (-(δ/g))
  have hz := mass_translate μ hK hg c 0
  rw [add_zero,zero_div,neg_zero] at hz
  rw [mass_translate μ hK hg,hz]
  rwa [abs_neg] at hu


open TopologicalSpace RealAxis

variable [MetricSpace X] [BorelSpace X] [SeparableSpace X]
    {P Q : ProbabilityMeasure X} {g c δ r s : ℝ}

/-- The two alignment errors may come from distinct lifts. Their square
roots enter the probability metric. The common-matrix mass term remains
linear in the physical mass difference δ. -/
theorem aligned (hg : 0 < g)
    (h₁ : BLBound (P : Measure X) (massLaw μ hK g c : Measure X) r)
    (h₂ : BLBound (Q : Measure X) (massLaw μ hK g (c+δ) : Measure X) s) :
    dist (ScaledLP.homeo.symm P) (ScaledLP.homeo.symm Q) ≤
      3 * (Real.sqrt r + Real.sqrt s) + 6*peak*|δ/g| := by
  have hh := h₁.scaled_triangle h₂
  have hp := mass_lp μ hK hg.ne' c δ
  rw [levyProkhorovDist_comm] at hp
  linarith only [hh,hp]

/-- Supply the aligned Gaussian comparison in §11. The first path is
lifted to the second path's matrix. An exact endpoint uses zero BL
error on that side. The two endpoints retain their order in the signed
mass reading. -/
theorem translation {N C α e V : ℝ} (hg : 0 < g)
    (h₁ : BLBound (P : Measure X) (massLaw μ hK g c : Measure X) r)
    (h₂ : BLBound (Q : Measure X) (massLaw μ hK g (c+δ) : Measure X) s)
    (hscale : 12*peak ≤ C*N^(1/2:ℝ)*g)
    (hr : Lifts.Reading α e (N^(1/4:ℝ)*δ) V)
    (he : 3 * (Real.sqrt r + Real.sqrt s) ≤ e) :
    Lifts.Translation N C α e V (dist (ScaledLP.homeo.symm P) (ScaledLP.homeo.symm Q)) := by
  refine ⟨δ,hr,(aligned μ hK hg h₁ h₂).trans (add_le_add he ?_)⟩
  rw [abs_div,abs_of_pos hg,← mul_div_assoc,div_le_iff₀ hg]
  linarith only [mul_le_mul_of_nonneg_right hscale (abs_nonneg δ)]


section Operator
open FixedMass
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable

variable {R : Lifts.MatrixData → Ω × ℝ → UnitTorusOperator} (G : Lifts.MatrixData)
    (hR : Measurable (R G))

/-- H⁻¹⁶ law of an inverse at the common matrix G. The inverse version
is supplied as a measurable function of the residual sample and shifted
scalar coefficient. Only measurability for the chosen G is required. -/
def matrixLaw (g c : ℝ) : Law :=
  massLaw μ (kernel16_continuous.measurable.comp hR) g c

/-- At the second path's matrix, only the first endpoint needs alignment.
The mass reading is oriented from the first aligned mass c to c+δ. -/
theorem matrix_translation {P Q : Law} {N C α e V : ℝ} (hg : 0 < g)
    (h₁ : BLBound (P : Measure Fourier) (matrixLaw μ G hR g c : Measure Fourier) r)
    (h₂ : Q = matrixLaw μ G hR g (c+δ))
    (hscale : 12*peak ≤ C*N^(1/2:ℝ)*g)
    (hr : Lifts.Reading α e (N^(1/4:ℝ)*δ) V)
    (he : 3 * Real.sqrt r ≤ e) :
    Lifts.Translation N C α e V (dist (ScaledLP.homeo.symm P) (ScaledLP.homeo.symm Q)) := by
  refine translation μ (kernel16_continuous.measurable.comp hR) (c := c) (s := 0)
    hg h₁ ?_ hscale hr (by simpa using he)
  rw [h₂,matrixLaw]
  intro f _ _ _
  rw [sub_self,abs_zero]

end Operator

end Critical.CoarseShift
