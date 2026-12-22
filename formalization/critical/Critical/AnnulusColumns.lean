import Critical.AnnulusDual

noncomputable section
namespace Critical.Shield.Method.Vary.Lens.Annular
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularColumnsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 270000
variable {Ω : Type} [MeasurableSpace Ω] {v R : Ω → Operator} {K : ℝ} {a L : Operator}






open TopologicalSpace

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [SeparableSpace H] [SecondCountableTopology (H →L[ℝ] ℝ)]


def column (x : UnitTorusL2) (T : H →L[ℝ] Operator) : H →L[ℝ] UnitTorusL2 :=
  ((ContinuousLinearMap.apply ℂ UnitTorusL2 x).restrictScalars ℝ).comp T

private theorem finite_image {V : Ω → H →L[ℝ] UnitTorusL2}
    (h : ∀ u, StronglyMeasurable (fun z => V z u)) (s : Finset (Grid 4)) :
    StronglyMeasurable (fun z => ((finiteSlots s).restrictScalars ℝ).comp (V z)) := by
  let e := torusOperatorMode 1
  let A (i) := (innerSL ℂ (e i)).restrictScalars ℝ
  let B (i) := ((ContinuousLinearMap.id ℂ ℂ).smulRight (e i)).restrictScalars ℝ
  have he : (fun z => ((finiteSlots s).restrictScalars ℝ).comp (V z)) =
      fun z => ∑ i ∈ s, (B i).comp ((A i).comp (V z)) := by
    funext z
    ext x : 1
    change finiteSlots s (V z x) = _
    rw [finiteSlots_apply,ContinuousLinearMap.sum_apply]
    simp only [HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply]
    rfl
  rw [he]
  refine Finset.stronglyMeasurable_sum _ fun i _ => ?_
  have hi : Continuous (fun x : H →L[ℝ] ℂ => (B i).comp x) := continuous_id.const_clm_comp _
  exact hi.comp_stronglyMeasurable
    (functional_measured (T:=fun z => (A i).comp (V z)) fun x =>
      ((A i).continuous.comp_stronglyMeasurable (h x)).measurable)

theorem column_measured {L : Ω → H →L[ℝ] Operator}
    (h : ∀ u x, StronglyMeasurable (fun z => L z u x))
    (hR : StronglyMeasurable R) (hc : ∀ z, IsCompactOperator (R z)) (x : UnitTorusL2) :
    StronglyMeasurable (fun z => ((R z).restrictScalars ℝ).comp (column x (L z))) := by
  let V := fun z => ((R z).restrictScalars ℝ).comp (column x (L z))
  have hm (u : H) : StronglyMeasurable (fun z => V z u) := by
    have hh : Continuous (fun p : Operator × UnitTorusL2 => p.1 p.2) :=
      continuous_fst.clm_apply continuous_snd
    exact hh.comp_stronglyMeasurable (hR.prodMk (h u x))
  refine stronglyMeasurable_of_tendsto (atTop : Filter (Finset (Grid 4)))
    (f:=fun s z => ((finiteSlots s).restrictScalars ℝ).comp (V z))
    (finite_image hm) (tendsto_pi_nhds.mpr fun z => ?_)
  have hu : Continuous (fun B : Operator => (B.restrictScalars ℝ).comp (column x (L z))) := by
    refine Continuous.clm_comp_const ?_ _
    exact (ContinuousLinearMap.restrictScalarsIsometry ℂ UnitTorusL2 UnitTorusL2 ℝ ℝ).continuous
  exact (hu.tendsto _).comp (compressed_tendsto (hc z))

end Critical.Shield.Method.Vary.Lens.Annular
