import Critical.AnnulusDirections

noncomputable section
namespace Critical.Tangent.Cylindrical
open TopologicalSpace Set Filter Topology MeasureTheory
open scoped NNReal
set_option maxHeartbeats 240000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Type*} [MetricSpace F] [CompleteSpace F] {X : Ω → E}
    {V : Ω → F} {C : ℝ≥0} {S : Set Ω}

/-- An almost sure restriction of a source with rich shifts has dense range.
This allows the deterministic map to be specified only on actual samples. -/
theorem Rich.dense [BorelSpace E] (h : Rich (P.map X)) (hx : Measurable X)
    (hs : ∀ᵐ z ∂P, z ∈ S) : Dense (X '' S) := by
  obtain ⟨d,hd,ha⟩ := h
  have he : ∀ᵐ x ∂P.map X, x ∈ closure (X '' S) := by
    refine (ae_map_iff hx.aemeasurable isClosed_closure.measurableSet).mpr ?_
    exact hs.mono fun z hz => subset_closure (mem_image_of_mem X hz)
  have hc : ∀ᵐ x ∂P.map X, ∀ n, x + d n ∈ closure (X '' S) := by
    refine ae_all_iff.mpr fun n => ?_
    simpa only [one_smul] using (ha n 1).ae he
  letI : IsProbabilityMeasure (P.map X) := isProbabilityMeasure_map hx.aemeasurable
  obtain ⟨x,h⟩ := hc.exists
  intro y
  have h' : ∀ u, x + u ∈ closure (X '' S) :=
    fun u => hd.induction_on u (p:=fun u => x + u ∈ closure (X '' S))
      (isClosed_closure.preimage (continuous_const.add continuous_id)) h
  simpa only [add_sub_cancel] using h' (y-x)

theorem Rich.factor [BorelSpace E] (h : Rich (P.map X)) (hx : Measurable X)
    (hs : ∀ᵐ z ∂P, z ∈ S)
    (hp : ∀ z ∈ S, ∀ z' ∈ S, dist (V z) (V z') ≤ C * dist (X z) (X z')) :
    ∃ f : E → F, LipschitzWith C f ∧ ∀ᵐ z ∂P, f (X z) = V z := by
  classical
  let T := X '' S
  have hd : Dense T := h.dense hx hs
  have hr : ∀ t : T, ∃ z ∈ S, X z = t.val := fun t => t.property
  choose r hr he using hr
  let f (t : T) := V (r t)
  have hf : LipschitzWith C f := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [he] using hp _ (hr x) _ (hr y)
  have hc := (hd.uniformContinuous_extend hf.uniformContinuous).continuous
  refine ⟨hd.extend f,LipschitzWith.of_dist_le_mul ?_,?_⟩
  · refine hd.denseRange_val.induction_on₂
      (p:=fun x y => dist (hd.extend f x) (hd.extend f y) ≤ C * dist x y) ?_ ?_
    · exact isClosed_le ((hc.comp continuous_fst).dist (hc.comp continuous_snd))
        (continuous_const.mul (continuous_fst.dist continuous_snd))
    intro x y
    rw [hd.extend_eq hf.continuous x,hd.extend_eq hf.continuous y]
    exact hf.dist_le_mul x y
  filter_upwards [hs] with z hz
  let t : T := ⟨X z, mem_image_of_mem X hz⟩
  refine (hd.extend_eq hf.continuous t).trans ?_
  have h₀ := hp _ (hr t) z hz
  rw [he,show t.val = X z from rfl,dist_self,mul_zero] at h₀
  exact dist_le_zero.mp h₀

end Critical.Tangent.Cylindrical
