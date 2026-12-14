import FixedMass.PhysicalRoughGapMoments

/-! Fixed-order rough moments uniformly over the sample law and path
length. The one-threshold tail, which refers to the current screened path,
is the hypothesis in the continuation argument of v9, §§3.1 and 4.1. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000 in
theorem exists_screenedRoughKernelSupremum_moment_uniform
    {m δ α c strength : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hc : 0 < c)
    (hstrength : 0 < strength) {k₀ k : ℕ} (hk₀ : 1 ≤ k₀) (hk : 0 < k) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        {L r : ℝ}, L₀ ≤ L → ∀ (hr : 0 < r),
      r ≤ 1 → 2 * Real.pi * r ≤ 1 → 4 * (α * r ^ 2) ≤ 1 →
      ∀ (U : ScreeningPotentialSection Ω),
      (∀ᵐ ω ∂P, physicalScreeningGapAt m hm hr δ (U.operator ω)) →
      let ht := mul_pos hα (sq_pos_of_pos hr)
      let K := cutoffGreen m (r ^ 2) hm (pow_pos hr 2)
      let V := fun ω ↦ effectivePotential K (U.operator ω)
      let z := roughThreshold strength L k₀
      (∀ x : UnitTorus, P (physicalRoughKernelGood ht r z V x)ᶜ ≤
        ENNReal.ofReal (Real.exp (-(c * L * z ^ 2)))) →
      ∀ x : UnitTorus,
      Integrable (fun ω ↦ physicalRoughKernelSupremum ht r (V ω) x ^ k) P ∧
        (∫ ω, physicalRoughKernelSupremum ht r (V ω) x ^ k ∂P) ≤ (2 * z) ^ k := by
  obtain ⟨C,hC,hUniform⟩ := exists_physicalRoughKernelEnvelope_le_of_gap hm hδ hα
  obtain ⟨L₀,hSmall⟩ := eventually_atTop.1 (eventually_roughTail_mul_pow_le_threshold
    hc hstrength hC hk₀ k)
  refine ⟨max 1 L₀,le_max_left _ _,?_⟩
  intro Ω _ P _ L r hL hr hr₁ hπr hTime U hGap ht K V z hTail x
  have hL₁ : 1 ≤ L := (le_max_left _ _).trans hL
  have hL₀ : L₀ ≤ L := (le_max_right _ _).trans hL
  have hz : 0 ≤ z := by
    unfold z roughThreshold
    exact mul_nonneg (mul_nonneg hstrength.le (Real.rpow_nonneg (zero_le_one.trans hL₁) _))
      (pow_nonneg (by linarith only [Real.log_nonneg hL₁]) _)
  have hV : ∀ f, Measurable (fun ω ↦ V ω f) :=
    measurable_effectivePotential_total_apply U.operator U.bound_nonneg U.operator_norm_le
      U.operator_measurable m (r ^ 2) hm (pow_pos hr 2)
  let R (ω : Ω) := physicalRoughKernelSupremum ht r (V ω) x
  have hR : Measurable R := measurable_physicalRoughKernelSupremum ht hr V hV x
  have hR₀ (ω : Ω) : 0 ≤ R ω := physicalRoughKernelSupremum_nonneg ht hr (V ω) x
  have hEnv : ∀ᵐ ω ∂P, ∀ x' y, physicalRoughKernelEnvelope ht r (V ω) x' y ≤ C :=
    hGap.mono fun ω hω ↦ hUniform hr hr₁ hπr hTime U ω hω
  have hR₁ : ∀ᵐ ω ∂P, R ω ≤ C := hEnv.mono fun ω hω ↦
    (physicalRoughKernelSupremum_le_iff ht hr (V ω) x).2 fun a _ b ↦ hω a b
  refine ⟨(integrable_const (C ^ k)).mono' (hR.pow_const k).aestronglyMeasurable ?_,?_⟩
  · filter_upwards [hR₁] with ω hω
    rw [Real.norm_of_nonneg (pow_nonneg (hR₀ ω) _)]
    exact pow_le_pow_left₀ (hR₀ ω) hω k
  · have hP : P.real (physicalRoughKernelGood ht r z V x)ᶜ ≤ Real.exp (-(c * L * z ^ 2)) :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hTail x)).trans_eq (ENNReal.toReal_ofReal (Real.exp_nonneg _))
    have hExp : C ^ k * Real.exp (-(c * L * z ^ 2)) ≤ z ^ k := hSmall L hL₀
    calc
      _ ≤ z ^ k + C ^ k * P.real (physicalRoughKernelGood ht r z V x)ᶜ :=
        integral_physicalRoughKernelSupremum_le_tail P ht hr hz V hV x hEnv k
      _ ≤ 2 * z ^ k := by linarith only [(mul_le_mul_of_nonneg_left hP (pow_nonneg hC k)).trans hExp]
      _ ≤ (2 * z) ^ k := by
        rw [mul_pow]
        have h₂ : (2 : ℝ)^1 ≤ 2^k := pow_le_pow_right₀ (by norm_num) hk
        rw [pow_one] at h₂
        exact mul_le_mul_of_nonneg_right h₂ (pow_nonneg hz _)

end FixedMass
