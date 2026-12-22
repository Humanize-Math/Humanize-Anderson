import Critical.Result
import Critical.Membership

/-!
One sample space for all orders. Use the H⁻¹⁶ law and recover unweighted
Fourier coefficients by dividing by the positive weight. Simultaneous
membership follows by a countable intersection and monotonicity.
-/
noncomputable section
open PAM4D FixedMass MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal FixedMass
namespace Critical
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def raw (x : Fourier) (k : Mode) : ℂ := x k / (factor 16 k : ℂ)

theorem raw_continuous (k : Mode) : Continuous (fun x => raw x k) := by
  have hc : LipschitzWith 1 (fun x : Fourier => x k) :=
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
      exact lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (x-y) k
  exact hc.continuous.div_const _

def HasOrder (t : ℝ) (x : Fourier) : Prop :=
  Summable (fun k : Mode => ‖(factor t k : ℂ) * raw x k‖ ^ 2)

theorem measurable_order (t : ℝ) : MeasurableSet {x | HasOrder t x} := by
  let f (k : Mode) (x : Fourier) := ‖(factor t k : ℂ) * raw x k‖ ^ 2
  have he : {x | HasOrder t x} =
      {x | (∑' k, ENNReal.ofReal (f k x)) ≠ ⊤} := by
    ext x
    change Summable (fun k => f k x) ↔ _
    constructor
    · intro h
      rw [Set.mem_setOf, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) h]
      exact ENNReal.ofReal_ne_top
    · intro h
      have hh := ENNReal.summable_toReal (f := fun k => ENNReal.ofReal (f k x)) h
      simpa only [f, ENNReal.toReal_ofReal (sq_nonneg _)] using hh
  rw [he]
  have hm : Measurable (fun x => ∑' k, ENNReal.ofReal (f k x)) :=
    Measurable.ennreal_tsum (fun k => (((continuous_const.mul
      (raw_continuous k)).norm.pow 2).measurable.ennreal_ofReal))
  exact hm (measurableSet_singleton (⊤ : ℝ≥0∞)).compl

theorem HasOrder.mono {s t : ℝ} {x : Fourier} (h : HasOrder s x) (hst : s ≤ t) :
    HasOrder t x := by
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) ?_ h
  intro k
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (factor_pos _ _).le, Real.norm_of_nonneg (factor_pos _ _).le]
  apply pow_le_pow_left₀ (mul_nonneg (factor_pos _ _).le (norm_nonneg _))
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt
    (Real.rpow_le_rpow_of_exponent_le (energy_ge _) (neg_le_neg hst))) (norm_nonneg _)

theorem lower_has_order {t : ℝ} (h : t ≤ 16) (x : Fourier) :
    HasOrder t (lower (sub_nonneg.mpr h) x) := by
  have he (k : Mode) : (factor t k : ℂ) * raw (lower (sub_nonneg.mpr h) x) k = x k := by
    rw [raw, lower_apply, ← mul_div_assoc, ← mul_assoc, ← Complex.ofReal_mul,
      ← factor_add, add_sub_cancel, mul_div_cancel_left₀ _
        (Complex.ofReal_ne_zero.mpr (factor_pos _ _).ne')]
  unfold HasOrder
  simp_rw [he]
  simpa using (lp.memℓp x).summable (show 0 < (2 : ℝ≥0∞).toReal by norm_num)

theorem nonconstant {μ : Law} (h : QuadraticNonGaussian μ) (x : Fourier) :
    (μ : Measure Fourier) ≠ Measure.dirac x := by
  obtain ⟨_,L,_,_,hne⟩ := h
  intro heq
  apply hne (L x) 0
  rw [heq, Measure.map_dirac L.continuous.measurable, gaussianReal_zero_var]

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {φ : UnitTorusMollifier} {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
    {u : ℝ} {ν : ℝ → Law}

theorem simultaneous (h : ∀ t : ℝ, 0 < t → InOrder φ W u ν t) (m : ℝ) :
    ∀ᵐ x ∂(ν m : Measure Fourier), ∀ t : ℝ, 0 < t → HasOrder t x := by
  have hm (n : ℕ) : ∀ᵐ x ∂(ν m : Measure Fourier), HasOrder (1/((n:ℝ)+1)) x := by
    have hsmall : 1 / ((n:ℝ)+1) < 16 := by
      rw [div_lt_iff₀ (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    obtain ⟨_,hμ⟩ := h (1/((n:ℝ)+1)) (by positivity)
    obtain ⟨μ,_,⟨ht,he⟩ | ⟨ht,_⟩⟩ := hμ m
    · rw [← he, weaken, ProbabilityMeasure.toMeasure_map]
      exact (ae_map_iff (lower_continuous _).measurable.aemeasurable
        (measurable_order _)).mpr (.of_forall (lower_has_order ht))
    · exact (not_le_of_gt hsmall ht).elim
  filter_upwards [ae_all_iff.mpr hm] with x hx
  intro t ht
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt ht
  exact (hx n).mono hn.le

theorem Realization.law_eq {t : ℝ} (r r' : Realization φ W t) :
    r.law = r'.law := by
  funext z
  apply ProbabilityMeasure.toMeasure_injective
  rw [law,law, ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map]
  apply Measure.map_congr
  filter_upwards [r.coeff z,r'.coeff z] with ω h₁ h₂
  ext k
  exact (h₁ k).trans (h₂ k).symm

/-- All conclusions on the same H⁻¹⁶ kernel, using the canonical physical
realization in each stronger topology. -/
theorem Theorem11.common (h : Theorem11 φ W u) :
    ∃ ν, WindowLimit φ W u ν ∧
      (∀ m x, (ν m : Measure Fourier) ≠ Measure.dirac x) ∧
      (∀ m, ∀ᵐ x ∂(ν m : Measure Fourier), ∀ t : ℝ, 0 < t → HasOrder t x) ∧
      ∀ (t : ℝ) (ht : 0 < t) (m : ℝ), ∃ μ : Law,
        Tendsto (physicalRealization φ W ht).law (window φ W u (𝓝 m)) (𝓝 μ) ∧
        ((∃ h : t ≤ 16, weaken (sub_nonneg.mpr h) μ = ν m) ∨
         (∃ h : 16 ≤ t, μ = weaken (sub_nonneg.mpr h) (ν m))) := by
  obtain ⟨ν,hν,h⟩ := h
  refine ⟨ν,hν,fun m => nonconstant (hν.nonGaussian m), simultaneous h,?_⟩
  intro t ht m
  obtain ⟨r,hr⟩ := h t ht
  rw [Realization.law_eq (physicalRealization φ W ht) r]
  exact hr m
end Critical
