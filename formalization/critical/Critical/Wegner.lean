import Critical.Insertion
import Mathlib.Probability.Distributions.Gaussian
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Averaging over a common constant Gaussian mode, §6.3

The clipping restriction is not imposed inside the conditional Gaussian
integral. It enters only in the final covering of the exceptional event.
-/

noncomputable section
namespace Critical.Wegner
open MeasureTheory ProbabilityTheory Set Filter

private def M : ℝ := (Real.sqrt (2*Real.pi))⁻¹
private theorem hM : 0 < M := by unfold M; positivity

def weight (x : ℝ) : ℝ := (1 + x^2)⁻¹

def near (g t h : ℝ) := {z : ℝ | |t-g*z| ≤ h}

private theorem weight_pos (x : ℝ) : 0 < weight x := by unfold weight; positivity

private theorem weight_integrable (t g : ℝ) :
    Integrable (fun z => weight (t-g*z)) (gaussianReal 0 1) := by
  refine (integrable_const (1 : ℝ)).mono' (Measurable.aestronglyMeasurable
    (by unfold weight; fun_prop)) (ae_of_all _ fun z => ?_)
  rw [Real.norm_of_nonneg (weight_pos _).le]
  exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg _))

private def w := ∫ z, weight z ∂gaussianReal 0 1

private theorem hw : 0 < w := by
  have hi : Integrable weight (gaussianReal 0 1) := by
    simpa using weight_integrable 0 (-1)
  have he : Function.support weight = univ :=
    Set.eq_univ_of_forall (fun x => (weight_pos x).ne')
  unfold w
  rw [integral_pos_iff_support_of_nonneg (fun x => (weight_pos x).le) hi, he]
  simp

private theorem shift_sq {g : ℝ} (hg : 0 < g) (hg' : g ≤ 1) (t z : ℝ) :
    (t - g*z)^2 ≤ 2*t^2 + 2*z^2 := by
  have h : (g*z)^2 ≤ z^2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
  nlinarith only [h, sq_nonneg (t + g*z)]

/-- A lower bound on the conditional projected trace density. -/
theorem trace_lower {g : ℝ} (hg : 0 < g) (hg' : g ≤ 1) (t : ℝ) :
    w ≤ 2*(1+t^2) * ∫ z, weight (t-g*z) ∂gaussianReal 0 1 := by
  have hi : Integrable weight (gaussianReal 0 1) := by
    simpa using weight_integrable 0 (-1)
  rw [← integral_const_mul]
  apply integral_mono hi ((weight_integrable t g).const_mul _)
  intro z
  change weight z ≤ 2*(1+t^2) * weight (t-g*z)
  unfold weight
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
  nlinarith only [shift_sq hg hg' t z, mul_nonneg (sq_nonneg t) (sq_nonneg z)]

private theorem pdf_bound {g t h z : ℝ} (hg : 0 < g) (hg' : g ≤ 1)
    (hh : h ≤ 1) (hz : z ∈ near g t h) :
    gaussianPDFReal 0 1 z ≤ 4 * M / (1+t^2) := by
  have h1 : |t-g*z| ≤ 1 := le_trans hz hh
  have h2 : (t-g*z)^2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) h1 2
  have h3 := shift_sq hg hg' (t - g*z) (-z)
  rw [mul_neg, sub_neg_eq_add, sub_add_cancel, neg_sq] at h3
  have hs : 1+t^2 ≤ 4 * Real.exp (z^2/2) := by
    linarith only [h2,h3,Real.add_one_le_exp (z^2/2)]
  have he : gaussianPDFReal 0 1 z = M / Real.exp (z^2/2) := by
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, M]
    rw [neg_div, Real.exp_neg, ← div_eq_mul_inv]
  rw [he, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hs hM.le]

/-- Gaussian probability of a short translated spectral interval. -/
theorem near_upper {g h : ℝ} (hg : 0 < g) (hg' : g ≤ 1) (hh : 0 < h) (hh' : h ≤ g)
    (t : ℝ) : (gaussianReal 0 1).real (near g t h) ≤ (8*M*(h/g))/(1+t^2) := by
  have he : near g t h = Icc ((t-h)/g) ((t+h)/g) := by
    ext z
    simp only [near, mem_setOf_eq, abs_le,mem_Icc,div_le_iff₀ hg,le_div_iff₀ hg]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith only [h₁,h₂]
  have hm : MeasurableSet (near g t h) := he.symm ▸ measurableSet_Icc
  have hint : (gaussianReal 0 1).real (near g t h) =
      ∫ z in near g t h, gaussianPDFReal 0 1 z := by
    have hv := integral_gaussianReal_eq_integral_smul (μ := 0) (v := 1) one_ne_zero
      (f := (near g t h).indicator (fun _ => (1 : ℝ)))
    rw [integral_indicator_const _ hm, smul_eq_mul, mul_one] at hv
    refine hv.trans ?_
    rw [← integral_indicator hm]
    apply integral_congr_ae
    filter_upwards with z
    by_cases hz : z ∈ near g t h <;> simp [hz]
  have hf : volume (near g t h) ≠ ⊤ := by rw [he,Real.volume_Icc]; finiteness
  rw [hint]
  refine (integral_mono_ae (integrable_gaussianPDFReal 0 1).integrableOn
    ((integrableOn_const (C := 4 * M / (1+t^2))).mpr (Or.inr (lt_of_le_of_ne le_top hf)))
    (ae_restrict_of_forall_mem hm (fun z hz => pdf_bound hg hg' (hh'.trans hg') hz))).trans_eq ?_
  rw [setIntegral_const, he, Real.volume_real_Icc_of_le
    (div_le_div_of_nonneg_right (by linarith) hg.le), smul_eq_mul]
  ring

/-- Uniform in the location of the conditional eigenvalue and the two
small parameters. -/
def constant : ℝ := 16 * M / w

theorem constant_pos : 0 < constant := div_pos (mul_pos (by norm_num) hM) hw

theorem scalar {g h : ℝ} (hg : 0 < g) (hg' : g ≤ 1) (hh : 0 < h) (hh' : h ≤ g)
    (t : ℝ) : (gaussianReal 0 1).real (near g t h) ≤
      constant * (h/g) * ∫ z, weight (t-g*z) ∂gaussianReal 0 1 := by
  refine (near_upper hg hg' hh hh' t).trans ?_
  have hpos : 0 ≤ 8*M*(h/g) := (mul_nonneg (mul_nonneg (by norm_num) hM.le)
    (div_nonneg hh.le hg.le))
  have hl := mul_le_mul_of_nonneg_left (trace_lower hg hg' t) hpos
  unfold constant
  have h0 := hw
  have h1 : 0 < 1 + t^2 := by positivity
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ h1 h0]
  linarith only [hl]

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {g h : ℝ}

private def projected (g h : ℝ) (t W : Ω → ℝ) (x : Ω × ℝ) :=
  W x.1 * (near g (t x.1) h).indicator (fun _ => (1 : ℝ)) x.2

private def projectedTrace (g : ℝ) (t W : Ω → ℝ) (x : Ω × ℝ) :=
  W x.1 * weight (t x.1 - g*x.2)

private theorem projected_integrable {t W : Ω → ℝ} (ht : Measurable t) (hW : Measurable W)
    (hw : ∀ ω, W ω ∈ Icc (0 : ℝ) 1) :
    Integrable (projected g h t W) (μ.prod (gaussianReal 0 1)) ∧
    Integrable (projectedTrace g t W) (μ.prod (gaussianReal 0 1)) := by
  have hint : Integrable (fun x : Ω × ℝ => W x.1) (μ.prod (gaussianReal 0 1)) := by
    refine (integrable_const (1 : ℝ)).mono' (hW.comp measurable_fst).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (hw _).1]
    exact (hw _).2
  constructor
  · let event := {x : Ω × ℝ | |t x.1 - g*x.2| ≤ h}
    have he : MeasurableSet event := measurableSet_le
      ((ht.comp measurable_fst).sub (measurable_const.mul measurable_snd)).abs measurable_const
    have hh : projected g h t W = event.indicator (fun x => W x.1) := by
      funext x
      by_cases hx : x ∈ event
      · have hx' : x.2 ∈ near g (t x.1) h := hx
        rw [projected,indicator_of_mem hx,indicator_of_mem hx',mul_one]
      · have hx' : x.2 ∉ near g (t x.1) h := hx
        rw [projected,indicator_of_not_mem hx,indicator_of_not_mem hx',mul_zero]
    rw [hh]
    exact hint.indicator he
  · refine (integrable_const (1 : ℝ)).mono'
      (Measurable.aestronglyMeasurable (by unfold projectedTrace weight; fun_prop))
      (ae_of_all _ fun x => ?_)
    have hp := weight_pos (t x.1 - g*x.2)
    rw [projectedTrace, Real.norm_of_nonneg (mul_nonneg (hw x.1).1 hp.le)]
    exact (mul_le_of_le_one_left hp.le (hw x.1).2).trans
      (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg _)))

/-- Conditional averaging with the Fourier projection weight held fixed. -/
private theorem projected_bound {t W : Ω → ℝ}
    (hg : 0 < g) (hg' : g ≤ 1) (hh : 0 < h) (hh' : h ≤ g)
    (ht : Measurable t) (hW : Measurable W) (hw : ∀ ω, W ω ∈ Icc (0 : ℝ) 1) :
    (∫ x, projected g h t W x ∂μ.prod (gaussianReal 0 1)) ≤
      constant * (h/g) * ∫ x, projectedTrace g t W x ∂μ.prod (gaussianReal 0 1) := by
  obtain ⟨hm,htr⟩ := projected_integrable (μ := μ) (g := g) (h := h) ht hW hw
  rw [integral_prod _ hm, integral_prod _ htr, ← integral_const_mul]
  apply integral_mono hm.integral_prod_left (htr.integral_prod_left.const_mul _)
  intro ω
  have he : MeasurableSet (near g (t ω) h) :=
    measurableSet_le (by fun_prop) measurable_const
  change (∫ z, W ω * (near g (t ω) h).indicator (fun _ => (1 : ℝ)) z ∂gaussianReal 0 1) ≤
    constant * (h/g) * ∫ z, W ω * weight (t ω - g*z) ∂gaussianReal 0 1
  rw [integral_const_mul, integral_indicator_const _ he, smul_eq_mul, mul_one, integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (scalar hg hg' hh hh' (t ω)) (hw ω).1).trans_eq (by ring)

/-- Equation (Weg) on the product of the nonconstant modes and the common
Gaussian scalar. `s` is a deterministic finite index set covering the low
spectrum when clipping is inactive. The trace bound is on the original
(unconditioned) law. -/
theorem estimate (hg : 0 < g) (hg' : g ≤ 1) (hh : 0 < h) (hh' : h ≤ g)
    (s : Finset ι) (t W : ι → Ω → ℝ) (total : Ω × ℝ → ℝ)
    (event clip : Set (Ω × ℝ))
    (ht : ∀ i ∈ s, Measurable (t i)) (hW : ∀ i ∈ s, Measurable (W i))
    (hw : ∀ i ∈ s, ∀ ω, W i ω ∈ Icc (0 : ℝ) 1)
    (hT : Integrable total (μ.prod (gaussianReal 0 1)))
    (hcover : ∀ x ∈ event, x ∉ clip → ∃ i ∈ s,
      1/2 ≤ W i x.1 ∧ |t i x.1 - g*x.2| ≤ h)
    (hover : ∀ x, ∑ i ∈ s, W i x.1 * weight (t i x.1 - g*x.2) ≤ total x) :
    (μ.prod (gaussianReal 0 1)).real event ≤
      2 * (constant * (h/g)) * (∫ x, total x ∂μ.prod (gaussianReal 0 1)) +
        (μ.prod (gaussianReal 0 1)).real clip := by
  have ha := mul_nonneg constant_pos.le (div_nonneg hh.le hg.le)
  have hi (i : ι) (his : i ∈ s) :=
    projected_integrable (μ := μ) (g := g) (h := h) (ht i his) (hW i his) (hw i his)
  refine Insertion.spectral_count s event clip (fun i => projected g h (t i) (W i))
    (fun i => projectedTrace g (t i) (W i)) total ha (fun i h => (hi i h).1)
    (fun i h => (hi i h).2) hT ?_ ?_ ?_ hover
  · intro i his x
    unfold projected
    exact mul_nonneg (hw i his x.1).1 (indicator_nonneg (fun _ _ => zero_le_one) _)
  · intro x hx hx'
    obtain ⟨i,his,h₁,h₂⟩ := hcover x hx hx'
    refine ⟨i,his,?_⟩
    change 1/2 ≤ W i x.1 * (near g (t i x.1) h).indicator (fun _ => (1 : ℝ)) x.2
    rw [indicator_of_mem (show x.2 ∈ near g (t i x.1) h from h₂), mul_one]
    exact h₁
  · exact fun i his => projected_bound hg hg' hh hh' (ht i his) (hW i his) (hw i his)

end Critical.Wegner
