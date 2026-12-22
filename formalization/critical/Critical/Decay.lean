import Critical.Condition
import Critical.GaussianPole
import Mathlib.Analysis.PSeries

/-!
Section 1.2. The remaining deterministic hypotheses concern the Fourier
expansion of the inverse for one fixed residual potential. Neither the
uniform Gaussian integral bound nor decay of the mass profile is an input.
-/
noncomputable section
open PAM4D FixedMass MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal FixedMass
namespace Critical
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- t is the spectrum in order of increasing absolute value and a_j is
the norm of the smoothed eigenfunction. B and C may depend on the residual
sample. No integrability in that sample is required. -/
structure SpectralExpansion (i : Cutoff) (r : FieldSample) where
  t : ℕ → ℝ
  a : ℕ → ℝ
  B : ℝ
  C : ℝ
  positive : 0 < B
  constant : 0 < C
  count : ∀ j : ℕ, (j:ℝ)+1 ≤ B * (1+|t j|)^2
  nonneg : ∀ j, 0 ≤ a j
  smooth : ∀ j, a j ≤ C / (1+|t j|)^4
  rankOne : ∀ c : ℝ, ∀ᵐ z ∂gaussianReal 0 1, scoreAt i c (r,z) ≤
    ∑' j, a j * |t j + c - coupling i.strength i.ε * z| ^ (-(1/2) : ℝ)

namespace SpectralExpansion
variable {i : Cutoff} {r : FieldSample} (h : SpectralExpansion i r)

theorem summable : Summable h.a := by
  have hs : Summable (fun n : ℕ => 1 / ((n:ℝ) + 1)^2) := by
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  refine (hs.mul_left (h.C*h.B^2)).of_nonneg_of_le h.nonneg fun j => (h.smooth j).trans ?_
  have hC := h.constant
  have hj := pow_le_pow_left₀ (by positivity) (h.count j) 2
  rw [mul_pow, ← pow_mul] at hj
  rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity), mul_assoc]
  exact mul_le_mul_of_nonneg_left hj hC.le

private theorem gpos (i : Cutoff) : 0 < coupling i.strength i.ε :=
  div_pos i.coupling_pos (Real.sqrt_pos.mpr i.length_pos)

def majorant (c : ℝ) :=
  ∑' j, h.a j * gaussianPole (coupling i.strength i.ε) (h.t j + c)

theorem dominates (c : ℝ) : conditioned i c r ≤ h.majorant c := by
  let g := coupling i.strength i.ε
  let Z := gaussianReal 0 1
  let F (j : ℕ) (z : ℝ) := h.a j * |h.t j + c - g*z| ^ (-(1/2):ℝ)
  have hn (j z) : 0 ≤ F j z := mul_nonneg (h.nonneg j) (Real.rpow_nonneg (abs_nonneg _) _)
  have hi (j) : Integrable (F j) Z :=
    (gaussianPole_integrable (gpos i) (h.t j + c)).const_mul _
  have he (j) : ∫ z, F j z ∂Z = h.a j * gaussianPole g (h.t j+c) :=
    integral_const_mul _ _
  obtain ⟨C,_,hb⟩ := gaussianPole_bound (gpos i)
  have hs : Summable (fun j => ∫ z, F j z ∂Z) := by
    apply (h.summable.mul_left C).of_nonneg_of_le (fun j => integral_nonneg (hn j))
    intro j
    rw [he, mul_comm C]
    exact mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (hb _)) (h.nonneg _)
  have hi' : Integrable (fun z => scoreAt i c (r,z)) Z :=
    (integrable_const (1 : ℝ)).mono'
      ((scoreAt_measurable i c).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (.of_forall fun z => scoreAt_bound i c (r,z))
  have hu : 0 ≤ ∑' j, ∫ z, F j z ∂Z := tsum_nonneg fun j => integral_nonneg (hn j)
  have he' : h.majorant c = ∑' j, ∫ z, F j z ∂Z := (tsum_congr he).symm
  rw [he', ← ENNReal.ofReal_le_ofReal_iff hu, conditioned, ofReal_integral_eq_lintegral_ofReal
    hi' (.of_forall fun z => detector_nonneg _), ENNReal.ofReal_tsum_of_nonneg
      (fun j => integral_nonneg (hn j)) hs]
  simp_rw [ofReal_integral_eq_lintegral_ofReal (hi _) (.of_forall (hn _))]
  rw [← lintegral_tsum (fun j => (hi j).aemeasurable.ennreal_ofReal)]
  apply lintegral_mono_ae
  filter_upwards [h.rankOne c] with z hz
  refine (ENNReal.ofReal_le_ofReal hz).trans ?_
  by_cases hs' : Summable (fun j => F j z)
  · exact (ENNReal.ofReal_tsum_of_nonneg (fun j => hn j z) hs').le
  · change ENNReal.ofReal (∑' j, F j z) ≤ _
    rw [tsum_eq_zero_of_not_summable hs', ENNReal.ofReal_zero]
    exact bot_le

theorem vanishes (h : SpectralExpansion i r) :
    Tendsto (fun c => conditioned i c r) (cocompact ℝ) (𝓝 0) := by
  obtain ⟨C,_,hb⟩ := gaussianPole_bound (gpos i)
  have hm : Tendsto h.majorant (cocompact ℝ) (𝓝 0) := by
    let F (c : ℝ) (j : ℕ) := h.a j * gaussianPole (coupling i.strength i.ε) (h.t j + c)
    have ht (j) : Tendsto (fun c => F c j) (cocompact ℝ) (𝓝 0) := by
      simpa only [F, Function.comp_def, mul_zero] using
        ((gaussianPole_vanish (gpos i)).comp
          (Homeomorph.addLeft (h.t j)).isClosedEmbedding.tendsto_cocompact).const_mul (h.a j)
    have hdom (c j) : ‖F c j‖ ≤ C * h.a j := by
      unfold F
      rw [norm_mul, Real.norm_of_nonneg (h.nonneg j), Real.norm_eq_abs, mul_comm C]
      exact mul_le_mul_of_nonneg_left (hb _) (h.nonneg j)
    simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence
      (f := F) (g := fun _ => 0) (h.summable.mul_left C) ht (.of_forall hdom)
  exact squeeze_zero (fun c => integral_nonneg fun _ => detector_nonneg _) h.dominates hm

end SpectralExpansion

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

theorem fixed_cutoff_decay (i : Cutoff)
    (h : ∀ᵐ r ∂(restLaw φ W i : Measure FieldSample), Nonempty (SpectralExpansion i r)) :
    Tendsto (score ∘ physicalLaw φ W i) (cocompact ℝ) (𝓝 0) := by
  haveI : (cocompact ℝ).IsCountablyGenerated := by
    rw [cocompact_eq_atBot_atTop]
    infer_instance
  have hv := tendsto_integral_filter_of_dominated_convergence (l := cocompact ℝ)
    (μ := (restLaw φ W i : Measure FieldSample)) (F := conditioned i) (f := fun _ => 0)
    (fun _ => 1) (.of_forall fun c => (conditioned_measurable i c).aestronglyMeasurable)
    (.of_forall fun c => .of_forall (conditioned_bound i c)) (integrable_const _)
    (h.mono fun _ hr => hr.some.vanishes)
  simpa only [Function.comp_def, score_conditioned, integral_zero] using hv

end Critical
