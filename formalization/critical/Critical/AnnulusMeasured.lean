import Critical.AnnulusColumns

noncomputable section
namespace Critical.Shield.Method.Vary.Lens.Annular
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularMeasuredInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000
set_option synthInstance.maxHeartbeats 140000
variable {Ω : Type} [MeasurableSpace Ω] {v R : Ω → Operator} {K : ℝ} {a L : Operator}






open TopologicalSpace

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [SeparableSpace H] [SecondCountableTopology (H →L[ℝ] ℝ)]


private theorem measured_lim {E : Type} [NormedAddCommGroup E]
    {f : Finset (Grid 4) → Ω → E} {g : Ω → E}
    (h : ∀ s, StronglyMeasurable (f s)) (ht : Tendsto f atTop (𝓝 g)) : StronglyMeasurable g :=
  stronglyMeasurable_of_tendsto atTop h ht

private def productL := ContinuousLinearMap.compL ℂ UnitTorusL2 UnitTorusL2 UnitTorusL2

private def right (x : Operator) := (productL.flip x).restrictScalars ℝ
private def left (x : Operator) := (productL x).restrictScalars ℝ

private theorem right_continuous : Continuous right :=
  (ContinuousLinearMap.restrictScalarsIsometry ℂ Operator Operator ℝ ℝ).continuous.comp
    productL.flip.continuous

private theorem projected_measured {L : Ω → H →L[ℝ] Operator}
    (h : ∀ u x, StronglyMeasurable (fun z => L z u x))
    (hR : StronglyMeasurable R) (hc : ∀ z, IsCompactOperator (R z))
    (s : Finset (Grid 4)) : StronglyMeasurable (fun z =>
      (right (finiteSlots s)).comp ((left (R z)).comp (L z))) := by
  let e := torusOperatorMode 1
  let C (i) := ((ContinuousLinearMap.smulRightL ℂ UnitTorusL2 UnitTorusL2)
    (innerSL ℂ (e i))).restrictScalars ℝ
  let M (i) (z) := ((R z).restrictScalars ℝ).comp (column (e i) (L z))
  have he : (fun z => (right (finiteSlots s)).comp ((left (R z)).comp (L z))) =
      fun z => ∑ i ∈ s, (C i).comp (M i z) := by
    funext z
    ext x y : 2
    change R z (L z x (finiteSlots s y)) = _
    rw [finiteSlots_apply,map_sum,map_sum,ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.sum_apply]
    simp only [map_smul,HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply]
    rfl
  rw [he]
  refine Finset.stronglyMeasurable_sum _ fun i _ => ?_
  have hi : Continuous (fun x : H →L[ℝ] UnitTorusL2 => (C i).comp x) :=
    continuous_id.const_clm_comp _
  exact hi.comp_stronglyMeasurable (column_measured h hR hc (e i))

/-- The derivative in all noise directions is strongly measurable in
operator norm after screening, even if the unscreened derivative is only
measurable when tested against fixed vectors. -/
theorem noise_measured {L : Ω → H →L[ℝ] Operator}
    (h : ∀ u x, StronglyMeasurable (fun z => L z u x))
    (hR : StronglyMeasurable R) (hc : ∀ z, IsCompactOperator (R z)) :
    StronglyMeasurable (Tangent.Region.compressed R L) := by
  let F (z) := (left (R z)).comp (L z)
  have he : Tangent.Region.compressed R L =
      fun z => -((right (R z)).comp (F z)) := by
    funext z
    ext u : 1
    rfl
  rw [he]
  apply StronglyMeasurable.neg
  refine measured_lim (E:=H →L[ℝ] Operator)
    (f:=fun s z => (right (R z)).comp ((right (finiteSlots s)).comp (F z)))
    (fun s => ?_) (tendsto_pi_nhds.mpr fun z => ?_)
  · have hh : Continuous (fun p : (Operator →L[ℝ] Operator) × (H →L[ℝ] Operator) =>
        p.1.comp p.2) := continuous_fst.clm_comp continuous_snd
    exact hh.comp_stronglyMeasurable ((right_continuous.comp_stronglyMeasurable hR).prodMk
      (projected_measured h hR hc s))
  · have hu : Continuous (fun X => (right X).comp (F z)) :=
      right_continuous.clm_comp_const _
    refine ((hu.tendsto _).comp (compressed_tendsto (hc z))).congr'
      (.of_forall fun s => ?_)
    ext u : 1
    exact (mul_assoc (F z u) (finiteSlots s) (R z)).symm

end Critical.Shield.Method.Vary.Lens.Annular
