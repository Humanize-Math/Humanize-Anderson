import Critical.BLTest
import Critical.Physical

/-! Section 13. Only the auxiliary variable for the gapped operator needs
finite moments. The comparison with the real inverse uses bounded tests. -/
noncomputable section
open Filter Topology MeasureTheory
namespace Critical

/-- All moments here belong to the centered, modified variable. A real shift
of the comparison variable is allowed at each observation point. -/
structure MomentTest (μ : ProbabilityMeasure ℝ) (r c : ℝ) where
  modified : ProbabilityMeasure ℝ
  shift : ℝ
  moment : Integrable (fun x : ℝ => |x| ^ 5) (modified : Measure ℝ)
  centered : (∫ x, x ∂(modified : Measure ℝ)) = 0
  third : c * r^2 ≤ ∫ x, x^3 ∂(modified : Measure ℝ)
  fifth : 400 * r^4 * (1 + ∫ x, |x| ^ 5 ∂(modified : Measure ℝ))^2 ≤ c
  compare : ∀ s ∈ ({r^3, 2*r^3} : Set ℝ),
    ‖charFun ((μ : Measure ℝ).map (fun x => x-shift)) s -
      charFun (modified : Measure ℝ) s‖ ≤ c/12 * r^11

theorem MomentTest.negative {μ : ProbabilityMeasure ℝ} {r c : ℝ}
    (h : MomentTest μ r c) (hr : 0 ≤ r) (ht : 2*r^3 ≤ 1) :
    witness (charFun (μ : Measure ℝ)) (r^3) ≤ -(c/4 * r^11) := by
  let ν := (μ : Measure ℝ).map (fun x => x-h.shift)
  haveI : IsProbabilityMeasure ν :=
    (μ.map (show Measurable (fun x : ℝ => x-h.shift) from
      measurable_id.sub measurable_const).aemeasurable).property
  have hn := witness_centered_scale h.moment h.centered hr ht h.third h.fifth
  rw [← witness_translate (μ : Measure ℝ) h.shift]
  have hw := le_of_abs_le (witness_error
    (fun s => norm_charFun_le_one (μ := (h.modified : Measure ℝ)) s)
    (fun s => norm_charFun_le_one (μ := ν) s) (r^3))
  have hl := h.compare (r^3) (by simp)
  have hu := h.compare (2*r^3) (by simp)
  unfold ν at hw
  linarith only [hn,hw,hl,hu]

namespace Scheme
variable {K X : Type*} [MetricSpace X]
    (e : X ≃ₜ Law) (S : Scheme Cutoff K X)

/-- The compact collection can depend on the observation scale, and
the third-moment lower bound can depend on the terminal family. -/
def ModifiedTests (c : ℝ) : Prop :=
  ∀ (i : ℕ → Cutoff) (a : ℕ → ℝ) (m : ℝ),
    Tendsto i atTop S.cutoff → Tendsto a atTop (𝓝 m) →
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ j in atTop,
      ∃ B : Set Test, IsCompact B ∧ (∀ f ∈ B, ‖f.val‖ ≤ Real.exp (c * scale j / 2)) ∧
      ∀ᶠ n in atTop, ∃ f ∈ B, Nonempty (MomentTest
        (testLaw f (e (S.coarse j (S.data (i n) (a n) j)))) (scale j)⁻¹ d)

theorem test_of_moments (hBL : BLControl e) {c C : ℝ} (hc : 0 < c)
    (herror : ∀ᶠ j in atTop, S.error j ≤ C * Real.exp (-c * scale j))
    (h : S.ModifiedTests e c) : S.TestEstimate (fun f => testLaw f ∘ e) := by
  apply S.testEstimate_of_BL _ hBL (fun f : Test => f.val) continuous_subtype_val
    (fun _ _ => rfl) hc herror
  intro i a m hi hm
  obtain ⟨d,hd,hB⟩ := h i a m hi hm
  refine ⟨d/4,by positivity,?_⟩
  filter_upwards [hB, scale_tendsto.eventually (eventually_ge_atTop (2:ℝ))] with j hj hn
  obtain ⟨B,hcomp,hsize,ht⟩ := hj
  refine ⟨B,hcomp,hsize,?_⟩
  filter_upwards [ht] with n htest
  obtain ⟨f,hf,⟨hpos⟩⟩ := htest
  refine ⟨f,hf,?_⟩
  have hp := scale_pos j
  have hsmall : 2 * (scale j)⁻¹ ^ 3 ≤ 1 := by
    rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hn 3]
  simpa only [phase, Function.comp_apply, inv_pow, div_eq_mul_inv] using
    hpos.negative (by positivity) hsmall

end Scheme
end Critical
