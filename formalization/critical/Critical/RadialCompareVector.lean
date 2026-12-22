import Critical.RadialMatrix

/-! Continuity of the inverse on each fixed vector, using the
varying matrix on a single graph-domain element at the limit. -/
noncomputable section
namespace Critical.Shield.VaryMatrix

open PAM4D FixedMass MeasureTheory Modes Readout Set Filter Topology Seed
open Alarm.Mass Trajectory.FirstContact
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 450000



namespace Path
variable {D : Set ℝ} (p : Path D) {V R : ℝ → UnitTorusOperator} {M : ℝ}

theorem generator (v : UnitTorusDomain) :
    ContinuousOn (fun x => (p.ref x).D v) D := by
  intro x hx
  have ht := ((p.diff_cont x x hx).tendsto.const_mul 4).mul_const (‖torusFreeGenerator 1 v‖)
  rw [p.diff_self,mul_zero,zero_mul] at ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    (.of_forall fun u => matrixKinetic_change (p.cube u) (p.cube x)
      (p.diff_nn u x) (p.diff_le u x) v) ht

theorem on_vector (hv : ContinuousOn V D)
    (hi : ∀ x ∈ D, IsDomainInverse
      ((p.ref x).D + (V x).toLinearMap.comp UnitTorusDomain.subtype) (R x))
    (hm : ∀ x ∈ D, ‖R x‖ ≤ M) (f : UnitTorusL2) :
    ContinuousOn (fun x => R x f) D := by
  intro x hx
  let v : UnitTorusDomain := ⟨R x f,(hi x hx).inDomain _⟩
  let A (u : ℝ) := (p.ref u).D + (V u).toLinearMap.comp UnitTorusDomain.subtype
  have hu : ContinuousOn (fun u => A u v) D :=
    (p.generator v).add (hv.clm_apply continuousOn_const)
  have he : A x v = f := (hi x hx).apply_inverse f
  have ht := ((tendsto_const_nhds (x := f)).sub (hu x hx).tendsto).norm.const_mul M
  rw [he,sub_self,norm_zero,mul_zero] at ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [self_mem_nhdsWithin] with u hu'
  have he' : R u (A u v) = R x f := (hi u hu').inverse_apply v
  rw [← he',← map_sub]
  exact ((R u).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hm u hu') (norm_nonneg _))

theorem expectation {Z : Type} [MeasurableSpace Z] (Q : ProbabilityMeasure Z)
    {A F : ℝ → Z → UnitTorusOperator}
    (hv : ∀ z, ContinuousOn (fun u => A u z) D)
    (hi : ∀ x ∈ D, ∀ z, IsDomainInverse
      ((p.ref x).D + (A x z).toLinearMap.comp UnitTorusDomain.subtype) (F x z))
    (hm : ∀ x ∈ D, ∀ z, ‖F x z‖ ≤ M) (hF : ∀ x ∈ D, Measurable (F x))
    (f : UnitTorusL2) :
    ContinuousOn (fun x => ∫ z, (⟪f,F x z f⟫_ℂ).re ∂(Q : Measure Z)) D := by
  apply continuousOn_of_dominated (bound := fun _ => ‖f‖ * (M*‖f‖))
  · intro x hx
    exact (Complex.continuous_re.measurable.comp
      ((innerSL ℂ f).measurable.comp ((hF x hx).apply_continuousLinearMap f))).aestronglyMeasurable
  · intro x hx
    refine .of_forall fun z => ?_
    rw [Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (((F x z).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hm x hx z) (norm_nonneg _))) (norm_nonneg _)))
  · exact integrable_const _
  · refine .of_forall fun z => ?_
    have he := p.on_vector (R := fun u => F u z) (hv z)
      (fun x hx => hi x hx z) (fun x hx => hm x hx z) f
    exact Complex.continuous_re.comp_continuousOn
      ((innerSL ℂ f).continuous.comp_continuousOn he)

end Path
end Critical.Shield.VaryMatrix
