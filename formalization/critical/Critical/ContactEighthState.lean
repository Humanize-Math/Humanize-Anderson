import Critical.ContactEighthRank
import Critical.ContactScalarVariance

/-! The quarter-time anisotropic heat test is a contraction of the
isotropic eighth-time test, including matrices on the cube boundary. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Contact
open PAM4D FixedMass MeasureTheory Modes Readout RealAxis RealAxis.HeatSymbol Stay Stay.Source
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 470000

variable {G : KineticMatrix} (hG : matrixCube G (1/8))
  {Ω : Type} [MeasurableSpace Ω] {δ : ℝ} (y : Contact Ω δ)
  (ha : y.a = matrixHeat G hG)


include ha in
theorem contract_eighth (f : UnitTorusL2) {A : ℝ} (hA : 0 ≤ A)
    (hf : ∀ x, ‖⟪physicalHeatVector y.eighth x,f⟫_ℂ‖ ≤ A) (z : UnitTorus) :
    ‖⟪y.reducedVector z,f⟫_ℂ‖ ≤ A := by
  have he : ⇑(y.eighthOperator f) =ᵐ[(volume : Measure UnitTorus)]
      (fun x => ⟪physicalHeatVector y.eighth x,f⟫_ℂ) :=
    physicalHeat_apply_eventuallyEq_inner _ _
  have hm := y.eighth_max hG ha hA f (by
    filter_upwards [he] with x hx
    rw [hx]
    exact hf x)
  have hc : Continuous y.quarterVector :=
    (y.reserved _).continuous.comp (continuous_physicalHeatVector _)
  let v := y.a.shortGreen y.s f
  have hv : (fun x => max ‖⟪y.quarterVector x,v⟫_ℂ‖ A) =ᵐ[(volume : Measure UnitTorus)]
      (fun _ => A) := by
    filter_upwards [y.quarter_inner v,hm] with x hx hi
    rw [hx,max_eq_right hi]
  rw [reducedVector,y.a.sym_short]
  exact max_eq_right_iff.mp (congrFun (Measure.eq_of_ae_eq hv
    ((hc.inner continuous_const).norm.max continuous_const) continuous_const) z)

theorem quarter_field (z : Ω) (x v : UnitTorus) :
    y.rawKernel (le_refl (1/4:ℝ)) z (x,v) =
      (y.S:ℂ) * ⟪y.reducedVector x,y.field z (y.reducedVector v)⟫_ℂ := by
  have he : y.G z - y.a.shortGreen y.s =
      y.a.shortGreen y.s * y.field z * y.a.shortGreen y.s :=
    screened_expansion y.frozen_free (y.inverse z) (y.screened_add z)
  rw [y.quarter_sandwich,he,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    ← y.a.sym_short]
  rfl

theorem field_meas (f : UnitTorusL2) : Measurable (fun z => y.field z f) := by
  have hm := measurable_operator_apply_random y.G
    (fun u => y.measurable.apply_continuousLinearMap u) (y.b.meas f)
  exact (y.b.meas f).neg.add (measurable_operator_apply_random y.b.V y.b.meas hm)

theorem field_bound {C : ℝ} (hc : 0 ≤ C) (h : ∀ z, ‖y.b.V z‖ ≤ C)
    (f : UnitTorusL2) (z : Ω) : ‖y.field z f‖ ≤ (C+C*(y.S/δ)*C)*‖f‖ := by
  have ht := y.positive
  have hd := y.pos
  refine ((y.field z).le_opNorm f).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact (norm_add_le _ _).trans (add_le_add (by rw [norm_neg]; exact h z)
    ((norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_mul (h z) (y.solve z).choose_spec.2 (norm_nonneg _) hc)) (h z)
      (norm_nonneg _) (by positivity))))

end Critical.Trajectory.FirstContact.Contact
