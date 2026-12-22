import PaperAlignment.PowerSmallTail

noncomputable section
namespace Critical.Shield.Method.Cloud
open MeasureTheory Set
open scoped ENNReal

/-- The factor on the small input ball may be complex, or indeed normed-space valued.
No integrability premise is needed when using the extended seminorm. -/
theorem SmallConclusion.normed {Ω : Type} {m : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] {μ : Measure Ω} {E : Set Ω} {A N Q:ℝ} (h : @SmallConclusion Ω m₀ μ m E A N Q)
    (hm : m ≤ m₀) (hA : 0 < A) {p : ℝ≥0∞} (hp : 2 ≤ p) (ht : p ≠ ∞)
    {Y : Type*} [NormedAddCommGroup Y] {Z : Ω → Y} (hZ : StronglyMeasurable[m] Z) :
    eLpNorm (E.indicator Z) p μ ≤
      ENNReal.ofReal (A ^ (-N/p.toReal)) * eLpNorm Z p μ +
      ENNReal.ofReal (Real.exp (-Q*A/(2*p.toReal))) * eLpNorm Z (2*p) μ := by
  by_cases he : eLpNorm Z p μ = ∞
  · have hc : ENNReal.ofReal (A ^ (-N/p.toReal)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hA _)).ne'
    rw [he,ENNReal.mul_top hc,top_add]
    exact le_top
  have hf : MemLp Z p μ := ⟨(hZ.mono hm).aestronglyMeasurable,lt_top_iff_ne_top.mpr he⟩
  have hh := h.2 p hp ht (fun x => ‖Z x‖) hZ.norm hf.norm
  have he' : E.indicator (fun x => ‖Z x‖) = fun x => ‖E.indicator Z x‖ := by
    funext x
    rw [norm_indicator_eq_indicator_norm]
  rwa [he',eLpNorm_norm,eLpNorm_norm,eLpNorm_norm] at hh
end Critical.Shield.Method.Cloud
end
