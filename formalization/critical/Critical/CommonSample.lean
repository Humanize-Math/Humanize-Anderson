import Critical.CommonKernel
import Critical.Uniqueness

/-!
A single random distribution with measurable values in every H⁻ᵗ.
The canonical probability space at mass m is Fourier with law ν m.
Recover the matrix coefficients of the kernel once from order 16,
then weight those coefficients in each order t. The same maps work
for each cutoff law. Their values outside H⁻ᵗ are set to zero.
-/

noncomputable section
namespace Critical
open PAM4D FixedMass MeasureTheory Filter Topology
open scoped ENNReal FixedMass
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] fourier_separable

def orderSample (t : ℝ) (x : Fourier) : Fourier := by
  classical
  exact if h : HasOrder t x then
    ⟨fun k => (factor t k : ℂ) * raw x k, memℓp_gen (by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h)⟩
    else 0

theorem orderSample_apply {x : Fourier} {t : ℝ} (h : HasOrder t x) (k : Mode) :
    orderSample t x k = (factor t k : ℂ) * raw x k := by
  rw [orderSample, dif_pos h]

private theorem coordinate_embedding :
    MeasurableEmbedding (fun x : Fourier => fun k : Mode => x k) := by
  have hc : Continuous (fun x : Fourier => fun k : Mode => x k) := by
    refine continuous_pi fun k => ?_
    have hl : LipschitzWith 1 (fun x : Fourier => x k) :=
      LipschitzWith.of_dist_le_mul fun x y => by
        rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
        exact lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (x-y) k
    exact hl.continuous
  exact hc.measurableEmbedding (fun x y h => by ext k; exact congrFun h k)

theorem orderSample_measurable (t : ℝ) : Measurable (orderSample t) := by
  apply coordinate_embedding.measurable_comp_iff.mp
  apply measurable_pi_lambda
  intro k
  have he : (fun x : Fourier => orderSample t x k) =
      {x | HasOrder t x}.indicator (fun x => (factor t k : ℂ) * raw x k) := by
    funext x
    by_cases h : HasOrder t x
    · rw [orderSample_apply h, Set.indicator_of_mem (show x ∈ {y | HasOrder t y} from h)]
    · rw [orderSample, dif_neg h, Set.indicator_of_not_mem
        (show x ∉ {y | HasOrder t y} from h)]
      rfl
  change Measurable (fun x : Fourier => orderSample t x k)
  rw [he]
  exact (measurable_const.mul (raw_continuous k).measurable).indicator (measurable_order t)

theorem orderSample_lower {t : ℝ} (ht : t ≤ 16) (x : Fourier) :
    orderSample t (lower (sub_nonneg.mpr ht) x) = x := by
  ext k
  rw [orderSample_apply (lower_has_order ht x), raw, lower_apply, ← mul_div_assoc, ← mul_assoc,
    ← Complex.ofReal_mul, ← factor_add, add_sub_cancel, mul_div_cancel_left₀ _
      (Complex.ofReal_ne_zero.mpr (factor_pos _ _).ne')]

theorem orderSample_of_le {t : ℝ} (ht : 16 ≤ t) (x : Fourier) :
    orderSample t x = lower (sub_nonneg.mpr ht) x := by
  have hh (k : Mode) : (factor t k : ℂ) * raw x k = lower (sub_nonneg.mpr ht) x k := by
    rw [raw, lower_apply, ← mul_div_assoc, div_eq_iff
      (Complex.ofReal_ne_zero.mpr (factor_pos _ _).ne'), mul_right_comm,
      ← Complex.ofReal_mul, ← factor_add, sub_add_cancel]
  have hx : HasOrder t x := by
    unfold HasOrder
    simp_rw [hh]
    simpa using (lp.memℓp (lower (sub_nonneg.mpr ht) x)).summable
      (show 0 < (2 : ℝ≥0∞).toReal by norm_num)
  ext k
  exact (orderSample_apply hx k).trans (hh k)

theorem orderSample_consistent {s t : ℝ} {x : Fourier} (hx : HasOrder s x) (hst : s ≤ t) :
    lower (sub_nonneg.mpr hst) (orderSample s x) = orderSample t x := by
  ext k
  rw [lower_apply, orderSample_apply hx, orderSample_apply (hx.mono hst),
    ← mul_assoc, ← Complex.ofReal_mul, ← factor_add, sub_add_cancel]

def orderLaw (t : ℝ) (ν : Law) : Law :=
  ν.map (orderSample_measurable t).aemeasurable

theorem orderLaw_compatible {t : ℝ} {μ ν : Law}
    (h : (∃ h : t ≤ 16, weaken (sub_nonneg.mpr h) μ = ν) ∨
         (∃ h : 16 ≤ t, μ = weaken (sub_nonneg.mpr h) ν)) :
    orderLaw t ν = μ := by
  rcases h with ⟨ht,rfl⟩ | ⟨ht,rfl⟩
  · apply ProbabilityMeasure.toMeasure_injective
    rw [orderLaw, weaken, ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      Measure.map_map (orderSample_measurable _) (lower_continuous _).measurable,
      show orderSample t ∘ lower (sub_nonneg.mpr ht) = id from funext (orderSample_lower ht),
      Measure.map_id]
  · apply ProbabilityMeasure.toMeasure_injective
    rw [orderLaw, weaken, ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      funext (orderSample_of_le ht)]

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {φ : UnitTorusMollifier} {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
    {u : ℝ} {ν : ℝ → Law}

/-- At a given cutoff the same full-measure set of noise samples
works in every positive order. -/
theorem orderSample_physical (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (i : Cutoff) (c : ℝ) :
    ∀ᵐ ω ∂(P : Measure Ω), ∀ t : ℝ, 0 < t → ∀ k : Mode,
      orderSample t (kernel φ W i c ω) k =
        (factor t k : ℂ) * torusOperatorKernelCoeff (inverse φ W i c ω) k.1 k.2 := by
  filter_upwards [inverse_valid φ W i c] with ω hω
  intro t ht
  have hr (k : Mode) : raw (kernel φ W i c ω) k =
      torusOperatorKernelCoeff (inverse φ W i c ω) k.1 k.2 := by
    rw [raw, kernel, kernel16_apply, mul_div_cancel_left₀ _
      (Complex.ofReal_ne_zero.mpr (factor_pos _ _).ne')]
  have hx : HasOrder t (kernel φ W i c ω) := by
    have hh := (lift_actual ht hω).2
    unfold HasOrder
    simp_rw [hr, ← hh]
    simpa using (lp.memℓp (Bands.lift ht (kernel φ W i c ω))).summable
      (show 0 < (2 : ℝ≥0∞).toReal by norm_num)
  intro k
  rw [orderSample_apply hx, hr]


theorem orderLaw_actual {t : ℝ} (ht : 0 < t) (z : Cutoff × ℝ) :
    orderLaw t (actual φ W z) = (physicalRealization φ W ht).law z := by
  apply orderLaw_compatible
  rcases le_total t 16 with h | h
  · exact Or.inl ⟨h, (physicalRealization φ W ht).compatible h z⟩
  · exact Or.inr ⟨h, by rw [Realization.law_eq (physicalRealization φ W ht)
      (weakerRealization φ W h), weaker_law]⟩

/-- At both ends of the weak convergence the laws are pushforwards
by the very same map. For t < 16 this map need not be continuous. -/
theorem InOrder.common_convergence {t : ℝ} (h : InOrder φ W u ν t) (ht : 0 < t) (m : ℝ) :
    Tendsto (orderLaw t ∘ actual φ W) (window φ W u (𝓝 m)) (𝓝 (orderLaw t (ν m))) := by
  obtain ⟨r,hr⟩ := h
  obtain ⟨μ,hμ,hcomp⟩ := hr m
  have he : orderLaw t ∘ actual φ W = r.law :=
    (funext (orderLaw_actual (φ := φ) (W := W) ht)).trans
      (Realization.law_eq (physicalRealization φ W ht) r)
  rw [he, orderLaw_compatible hcomp]
  exact hμ

set_option maxHeartbeats 900000 in
theorem InOrder.follow {t m : ℝ} (h : InOrder φ W u ν t) (ht : 0 < t)
    {J : Type*} {l : Filter J} (i : J → Cutoff) (c : J → ℝ)
    (hε : Tendsto (fun j => (i j).ε) l (𝓝 0))
    (hy : Tendsto (fun j => Cutoff.error u (i j)) l (𝓝 0))
    (hm : Tendsto (fun j => displacement φ W (i j) (c j)) l (𝓝 m)) :
    Tendsto (fun j => orderLaw t (physicalLaw φ W (i j) (c j))) l
      (𝓝 (orderLaw t (ν m))) := by
  have hw := (window_spec φ W (z := fun j => (i j,c j)) (k := l) (u := u) (l := 𝓝 m)).mpr
    ⟨Cutoff.tendsto_iff.mpr ⟨hε,hy⟩,hm⟩
  simpa only [Function.comp_def, actual] using (h.common_convergence ht m).comp hw

/-- All orders t > 0 on the single probability space (Fourier, ν m).
The coefficient formula is simultaneous, with one full-measure set
for the entire uncountable collection of t. -/
theorem Theorem11.common_sample (h : Theorem11 φ W u) :
    ∃ ν, WindowLimit φ W u ν ∧
      (∀ m, ∀ᵐ x ∂(ν m : Measure Fourier), ∀ t : ℝ, 0 < t → ∀ k : Mode,
        orderSample t x k = (factor t k : ℂ) * raw x k) ∧
      ∀ (t : ℝ) (ht : 0 < t) (m : ℝ),
        Tendsto (physicalRealization φ W ht).law (window φ W u (𝓝 m))
          (𝓝 (orderLaw t (ν m))) := by
  obtain ⟨ν,hν,_,hs,ho⟩ := h.common
  refine ⟨ν,hν,fun m => ?_,fun t ht m => ?_⟩
  · filter_upwards [hs m] with x hx
    exact fun t ht k => orderSample_apply (hx t ht) k
  · obtain ⟨μ,hμ,hcomp⟩ := ho t ht m
    rw [orderLaw_compatible hcomp]
    exact hμ

end Critical
