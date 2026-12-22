import FixedMass.QuadraticTightnessBoundary
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral

/-!
# The one-dimensional pole in the constant noise mode

A pole of exponent one half has uniformly small mass within distance r,
by comparison with Lebesgue measure. Away from this neighborhood a
bounded cap permits dominated convergence under the Gaussian law.
-/

noncomputable section
namespace Critical
open Filter Topology MeasureTheory ProbabilityTheory Set

def gaussianPole (g t : ℝ) : ℝ :=
  ∫ z : ℝ, |t-g*z| ^ (-(1/2) : ℝ) ∂gaussianReal 0 1

private def M : ℝ := (Real.sqrt (2*Real.pi))⁻¹
private theorem Mpos : 0 < M := by unfold M; positivity

/-- Only use the singular part on the positive half-line. The two sides
of the pole are related by a reflection of the change of variables. -/
private def half (r : ℝ) : ℝ → ℝ :=
  (Ioc 0 r).indicator (fun x => x ^ (-(1/2) : ℝ))

private theorem half_nonneg (r x : ℝ) : 0 ≤ half r x := by
  by_cases hx : x ∈ Ioc 0 r
  · rw [half, indicator_of_mem hx]
    exact Real.rpow_nonneg hx.1.le _
  · rw [half, indicator_of_not_mem hx]

private theorem half_measurable (r : ℝ) : Measurable (half r) :=
  Measurable.indicator (by fun_prop) measurableSet_Ioc

private theorem half_integral {r : ℝ} (hr : 0 < r) :
    (∫ x, half r x) = 2*Real.sqrt r := by
  rw [half, integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hr.le,
    integral_rpow (Or.inl (show (-1:ℝ) < -(1/2) by norm_num))]
  rw [show (-(1/2) : ℝ)+1 = 1/2 by norm_num, Real.zero_rpow (by norm_num : (1/2:ℝ) ≠ 0),
    Real.sqrt_eq_rpow]
  ring

private theorem half_affine {g r : ℝ} (hg : g ≠ 0) (hr : 0 < r) (t : ℝ) :
    Integrable (fun z => half r (t+g*z)) (gaussianReal 0 1) ∧
    (∫ z, half r (t+g*z) ∂gaussianReal 0 1) ≤ M*(|g|⁻¹*(2*Real.sqrt r)) := by
  have he : (∫ z, half r (t+g*z)) = |g|⁻¹*(2*Real.sqrt r) := by
    rw [Measure.integral_comp_mul_left (fun y => half r (t+y)), integral_add_left_eq_self,
      half_integral hr, abs_inv, smul_eq_mul]
  have hi : Integrable (fun z => half r (t+g*z)) := by
    by_contra hn
    rw [integral_undef hn] at he
    exact (show 0 < |g|⁻¹*(2*Real.sqrt r) by positivity).ne he
  have hbound (z : ℝ) : ‖gaussianPDFReal 0 1 z * half r (t+g*z)‖ ≤ M*half r (t+g*z) := by
    rw [norm_mul, Real.norm_of_nonneg (half_nonneg _ _)]
    exact mul_le_mul_of_nonneg_right (FixedMass.norm_standardGaussian_density_le_normalizer z)
      (half_nonneg _ _)
  have hval : Integrable (fun z => gaussianPDFReal 0 1 z * half r (t+g*z)) :=
    (hi.const_mul M).mono' ((measurable_gaussianPDFReal 0 1).mul
      ((half_measurable r).comp (by fun_prop))).aestronglyMeasurable (ae_of_all _ hbound)
  constructor
  · rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
      integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
        (ae_of_all _ fun _ => gaussianPDF_lt_top)]
    simpa only [toReal_gaussianPDF, smul_eq_mul] using hval
  · rw [integral_gaussianReal_eq_integral_smul one_ne_zero, ← he, ← integral_const_mul]
    exact integral_mono hval (hi.const_mul M) fun z =>
      (le_abs_self _).trans (hbound z)

private def capped (g r t z : ℝ) : ℝ :=
  min (|t-g*z| ^ (-(1/2) : ℝ)) (r ^ (-(1/2) : ℝ))

private theorem capped_nonneg {r : ℝ} (hr : 0 < r) (g t z : ℝ) :
    0 ≤ capped g r t z :=
  le_min (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg hr.le _)

private theorem capped_bound {r : ℝ} (hr : 0 < r) (g t z : ℝ) :
    ‖capped g r t z‖ ≤ r ^ (-(1/2) : ℝ) := by
  rw [Real.norm_of_nonneg (capped_nonneg hr g t z)]
  exact min_le_right _ _

private theorem capped_measurable (g r t : ℝ) : Measurable (capped g r t) := by
  unfold capped
  fun_prop

private theorem capped_integrable {r : ℝ} (hr : 0 < r) (g t : ℝ) :
    Integrable (capped g r t) (gaussianReal 0 1) :=
  (integrable_const _).mono' (capped_measurable g r t).aestronglyMeasurable
    (ae_of_all _ (capped_bound hr g t))

private theorem pole_le {r : ℝ} (hr : 0 < r) (g t z : ℝ) :
    |t-g*z| ^ (-(1/2) : ℝ) ≤
      capped g r t z + half r (t+(-g)*z) + half r (-t+g*z) := by
  have hc := capped_nonneg hr g t z
  have hl := half_nonneg r (t+(-g)*z)
  have hu := half_nonneg r (-t+g*z)
  by_cases h : r ≤ |t-g*z|
  · have hh := Real.rpow_le_rpow_of_nonpos hr h (show (-(1/2):ℝ) ≤ 0 by norm_num)
    rw [capped, min_eq_left hh]
    exact (le_add_of_nonneg_right hl).trans (le_add_of_nonneg_right hu)
  · have hs := (not_le.mp h).le
    rcases lt_trichotomy (t-g*z) 0 with hn | hz | hp
    · have he : -t+g*z = |t-g*z| := by rw [abs_of_neg hn]; ring
      rw [he, half, indicator_of_mem (show |t-g*z| ∈ Ioc 0 r from
        ⟨abs_pos.mpr hn.ne, hs⟩)]
      exact le_add_of_nonneg_left (add_nonneg hc hl)
    · rw [hz, abs_zero, Real.zero_rpow (by norm_num : (-(1/2):ℝ) ≠ 0)]
      exact add_nonneg (add_nonneg hc hl) hu
    · have he : t+(-g)*z = |t-g*z| := by rw [abs_of_pos hp]; ring
      rw [he, half, indicator_of_mem (show |t-g*z| ∈ Ioc 0 r from
        ⟨abs_pos.mpr hp.ne', hs⟩)]
      exact (le_add_of_nonneg_left hc).trans (le_add_of_nonneg_right hu)

private theorem pole_estimate {g r : ℝ} (hg : 0 < g) (hr : 0 < r) (t : ℝ) :
    Integrable (fun z : ℝ => |t-g*z| ^ (-(1/2) : ℝ)) (gaussianReal 0 1) ∧
    gaussianPole g t ≤ (∫ z, capped g r t z ∂gaussianReal 0 1) + 4*M*g⁻¹*Real.sqrt r := by
  obtain ⟨hi, hI⟩ := half_affine (neg_ne_zero.mpr hg.ne') hr t
  obtain ⟨hj, hJ⟩ := half_affine hg.ne' hr (-t)
  have hc := capped_integrable hr g t
  have hm := (hc.add hi).add hj
  have h : Integrable (fun z : ℝ => |t-g*z| ^ (-(1/2) : ℝ)) (gaussianReal 0 1) := by
    refine hm.mono' (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact pole_le hr g t z
  refine ⟨h, (integral_mono h hm (pole_le hr g t)).trans ?_⟩
  rw [integral_add' (hc.add hi) hj, integral_add' hc hi]
  rw [abs_neg, abs_of_pos hg] at hI
  rw [abs_of_pos hg] at hJ
  linarith only [hI, hJ]

theorem gaussianPole_integrable {g : ℝ} (hg : 0 < g) (t : ℝ) :
    Integrable (fun z : ℝ => |t-g*z| ^ (-(1/2) : ℝ)) (gaussianReal 0 1) :=
  (pole_estimate hg zero_lt_one t).1

theorem gaussianPole_nonneg (g t : ℝ) : 0 ≤ gaussianPole g t :=
  integral_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) _)

theorem gaussianPole_bound {g : ℝ} (hg : 0 < g) :
    ∃ C : ℝ, 0 < C ∧ ∀ t, |gaussianPole g t| ≤ C := by
  have hp := Mpos
  refine ⟨1 + 4*M*g⁻¹, by positivity, fun t => ?_⟩
  rw [abs_of_nonneg (gaussianPole_nonneg g t)]
  refine (pole_estimate hg zero_lt_one t).2.trans ?_
  have hcap : (∫ z, capped g 1 t z ∂gaussianReal 0 1) ≤ 1 := by
    have hu := integral_mono (capped_integrable zero_lt_one g t)
      (integrable_const ((1:ℝ) ^ (-(1/2) : ℝ)))
      (fun z => min_le_right (|t-g*z| ^ (-(1/2) : ℝ)) _)
    simpa using hu
  simpa using add_le_add hcap (le_refl (4*M*g⁻¹))

private theorem capped_vanish {r : ℝ} (hr : 0 < r) (g : ℝ) :
    Tendsto (fun t => ∫ z, capped g r t z ∂gaussianReal 0 1) (cocompact ℝ) (𝓝 0) := by
  have ht (z : ℝ) : Tendsto (fun t => capped g r t z) (cocompact ℝ) (𝓝 0) := by
    have hu : Tendsto (fun t : ℝ => |t-g*z|) (cocompact ℝ) atTop := by
      simpa only [Real.norm_eq_abs, sub_eq_add_neg, Function.comp_def]
        using tendsto_norm_cocompact_atTop.comp
          (Homeomorph.addRight (-(g*z))).isClosedEmbedding.tendsto_cocompact
    have hp := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/2)).comp hu
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hp
      (fun t => capped_nonneg hr g t z) (fun _ => min_le_left _ _)
  haveI : (cocompact ℝ).IsCountablyGenerated := by
    rw [cocompact_eq_atBot_atTop]
    infer_instance
  have hd := tendsto_integral_filter_of_dominated_convergence
    (μ := gaussianReal 0 1) (l := cocompact ℝ) (F := capped g r) (f := fun _ => 0)
    (fun _ => r ^ (-(1/2) : ℝ))
    (.of_forall fun t => (capped_measurable g r t).aestronglyMeasurable)
    (.of_forall fun t => ae_of_all _ (capped_bound hr g t))
    (integrable_const _) (ae_of_all _ ht)
  simpa only [integral_zero] using hd

theorem gaussianPole_vanish {g : ℝ} (hg : 0 < g) :
    Tendsto (gaussianPole g) (cocompact ℝ) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hlim : Tendsto (fun r : ℝ => 4*M*g⁻¹*Real.sqrt r) (𝓝[>] 0) (𝓝 0) := by
    have hs : Tendsto Real.sqrt (𝓝[>] (0:ℝ)) (𝓝 (Real.sqrt 0)) :=
      Real.continuous_sqrt.continuousAt.continuousWithinAt
    simpa using hs.const_mul (4*M*g⁻¹)
  have hsmall := hlim.eventually (gt_mem_nhds (half_pos hε))
  obtain ⟨r, hr, hδ⟩ := ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and hsmall).exists
  filter_upwards [(capped_vanish hr g).eventually (gt_mem_nhds (half_pos hε))] with t ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (gaussianPole_nonneg _ _)]
  exact lt_of_le_of_lt (pole_estimate hg hr t).2
    ((add_lt_add ht hδ).trans_eq (add_halves ε))

end Critical
