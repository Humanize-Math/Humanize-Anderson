import Critical.AnnulusFrozenTransform
import Critical.LocalMajorant
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! T:maj at real exponents. The moments are genuine Lᵖ norms
for nonnegative integrable powers. The dominating inequality
itself implies the required p-th moment of the target. -/
noncomputable section
namespace Critical.Majorant
open MeasureTheory Filter Set
open scoped ENNReal Topology
set_option maxHeartbeats 920000

variable {α Λ : Type*} [MeasurableSpace α] [MeasurableSpace Λ]
  {μ : Measure α} {π : Measure Λ} {p q : ℝ} {F : α → ℝ} {Y : Λ → α → ℝ}

theorem moment_nonneg (h : ∀ x, 0 ≤ F x) : 0 ≤ moment μ p F :=
  Real.rpow_nonneg (integral_nonneg (fun x => Real.rpow_nonneg (h x) _)) _

theorem moment_norm (hp : 0 < p) (hm : Measurable F) (hn : ∀ x, 0 ≤ F x)
    (hi : Integrable (fun x => F x ^ p) μ) :
    eLpNorm F (ENNReal.ofReal p) μ = ENNReal.ofReal (moment μ p F) := by
  rw [(mem hp hm hn hi).eLpNorm_eq_integral_rpow_norm
    (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top]
  simp only [moment,one_div,ENNReal.toReal_ofReal hp.le,Real.norm_of_nonneg (hn _)]

theorem moment_meas [SFinite μ] (p : ℝ) (hy : Measurable (Function.uncurry Y)) :
    Measurable (fun t => moment μ p (Y t)) :=
  ((hy.pow_const p).stronglyMeasurable.integral_prod_right'.measurable).pow_const _

theorem reduce [IsProbabilityMeasure μ] (hp : 0 < p) (hq : p ≤ q)
    (hm : Measurable F) (hn : ∀ x, 0 ≤ F x)
    (hi : Integrable (fun x => F x ^ q) μ) :
    Integrable (fun x => F x ^ p) μ ∧ moment μ p F ≤ moment μ q F := by
  have hq' := hp.trans_le hq
  have h := (mem hq' hm hn hi).mono_exponent (ENNReal.ofReal_le_ofReal hq)
  have he := (integrable_norm_rpow_iff hm.aestronglyMeasurable
    (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top).mpr h
  simp only [Real.norm_of_nonneg (hn _),ENNReal.toReal_ofReal hp.le] at he
  refine ⟨he,?_⟩
  have hu := eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hq)
    (μ := μ) hm.aestronglyMeasurable
  rwa [moment_norm hp hm hn he,moment_norm hq' hm hn hi,
    ENNReal.ofReal_le_ofReal_iff (moment_nonneg hn)] at hu

theorem moment_mean [IsProbabilityMeasure μ] (hp : 1 ≤ p)
    (hm : Measurable F) (hn : ∀ x, 0 ≤ F x)
    (hi : Integrable (fun x => F x ^ p) μ) :
    Integrable F μ ∧ (∫ x, F x ∂μ) ≤ moment μ p F := by
  simpa only [moment,one_div,inv_one,Real.rpow_one] using reduce zero_lt_one hp hm hn hi

theorem dominated_power [IsProbabilityMeasure μ] [SFinite π] {R : α → ℝ}
    (hp : 1 < p) (hm : Measurable F) (hn : ∀ x, 0 ≤ F x)
    (hy : Measurable (Function.uncurry Y)) (yn : ∀ t x, 0 ≤ Y t x)
    (yi : ∀ t, Integrable (fun x => Y t x ^ p) μ)
    (hr : Measurable R) (rn : ∀ x, 0 ≤ R x) (ri : Integrable (fun x => R x ^ p) μ)
    (ha : Integrable (fun t => moment μ p (Y t)) π)
    (hu : ∀ᵐ x ∂μ, F x ≤ (∫ t, Y t x ∂π) + R x) :
    Integrable (fun x => F x ^ p) μ := by
  let S (n : ℕ) (x : α) := min (F x) (n:ℝ)
  have hs (n : ℕ) : Measurable (S n) := hm.min measurable_const
  have hn' (n : ℕ) (x : α) : 0 ≤ S n x := le_min (hn _) (Nat.cast_nonneg _)
  have hp' := zero_lt_one.trans hp
  have hi (n : ℕ) : Integrable (fun x => S n x ^ p) μ := by
    refine (integrable_const ((n:ℝ)^p)).mono' ((hs n).pow_const p).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hn' _ _) _)]
    exact Real.rpow_le_rpow (hn' _ _) (min_le_right _ _) hp'.le
  let K := (∫ t, moment μ p (Y t) ∂π) + moment μ p R
  have hb (n : ℕ) : eLpNorm (S n) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal K := by
    rw [moment_norm hp' (hs n) (hn' n) (hi n)]
    exact ENNReal.ofReal_le_ofReal (minkowski hp (hs n) (hn' n) (hi n) hy yn yi hr rn ri
      (fun _ => le_rfl) ha (hu.mono fun _ h => (min_le_left _ _).trans h))
  have ht : ∀ᵐ x ∂μ, Tendsto (fun n => S n x) atTop (𝓝 (F x)) := by
    filter_upwards with x
    exact tendsto_const_nhds.congr' ((tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (F x))).mono fun n h => (min_eq_left h).symm)
  have hf : MemLp F (ENNReal.ofReal p) μ := by
    refine ⟨hm.aestronglyMeasurable,
      lt_of_le_of_lt (Lp.eLpNorm_lim_le_liminf_eLpNorm
        (fun n => (hs n).aestronglyMeasurable) F ht) ?_⟩
    exact lt_of_le_of_lt (liminf_le_of_le (by isBoundedDefault)
      (fun b h => by obtain ⟨n,hn⟩ := h.exists;exact hn.trans (hb n))) ENNReal.ofReal_lt_top
  have he := (integrable_norm_rpow_iff hm.aestronglyMeasurable
    (ENNReal.ofReal_pos.mpr hp').ne' ENNReal.ofReal_ne_top).mpr hf
  simpa only [Real.norm_of_nonneg (hn _),ENNReal.toReal_ofReal hp'.le] using he

end Critical.Majorant