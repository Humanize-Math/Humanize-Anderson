import Critical.AnnulusDiagonal

noncomputable section
namespace Critical.Tangent.Cylindrical
open TopologicalSpace Set Filter Topology MeasureTheory
open scoped NNReal
set_option maxHeartbeats 230000



variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [SeparableSpace F]


private theorem sub_nhds (s : ℝ) :
    Tendsto (fun t => t-s) (𝓝[≠] s) (𝓝[≠] (0:ℝ)) ∧
    Tendsto (fun t => s-t) (𝓝[≠] s) (𝓝[≠] (0:ℝ)) := by
  constructor
  · refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [sub_self] using
        (show Tendsto id (𝓝[≠] s) (𝓝 s) from nhdsWithin_le_nhds).sub_const s
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact sub_ne_zero.mpr ht
  · refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [sub_self] using
        (tendsto_const_nhds (x:=s)).sub
          (show Tendsto id (𝓝[≠] s) (𝓝 s) from nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact sub_ne_zero.mpr (Ne.symm ht)

theorem line_sum (f : E → F) (x u v : E) :
    ∀ᵐ s : ℝ, ∀ {A B C : F}, HasLineDerivAt ℝ f A (x-s • v) u →
      HasLineDerivAt ℝ f B (x-s • v) v → HasLineDerivAt ℝ f C (x-s • v) (u+v) →
      A+B = C := by
  let G (s t : ℝ) := (t-s)⁻¹ • (f (x-s • v+(t-s) • u) - f (x-s • v))
  filter_upwards [diagonal G] with s h
  intro A B C ha hb hc
  suffices hh : A = C-B by exact eq_sub_iff_add_eq.mp hh
  refine h (ha.tendsto_slope_zero.comp (sub_nhds s).1) ?_
  refine ((hc.tendsto_slope_zero.sub hb.tendsto_slope_zero).comp (sub_nhds s).2).congr'
    (.of_forall fun t => ?_)
  dsimp only [Function.comp_def,G]
  rw [← smul_sub,sub_sub_sub_cancel_right,
    show x-s • v + (s-t) • v = x-t • v by rw [sub_smul];abel,
    show x-s • v + (s-t) • (u+v) = x-t • v + (s-t) • u by
      rw [smul_add,sub_smul,sub_smul];abel]

end Critical.Tangent.Cylindrical
