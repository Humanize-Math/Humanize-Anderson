import Critical.AlarmForceInputs

/-! Physical amplitudes written directly as integrals of centered
products with the inserted spatial pair. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Set ShortTest
open scoped FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2

set_option maxHeartbeats 920000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]


namespace Force
variable {V D : Z → UnitTorusOperator} {a : RealAxis.HeatSymbol} {x : ℝ}

def charge (μ : Measure Z) (V : Z → UnitTorusOperator) (a : RealAxis.HeatSymbol)
    (x : ℝ) (u : UnitTorusL2) (X : Z → ℂ) :=
  ∫ y, kernel a x y * covariance μ (fun z => split V x u z y) X

def projected (μ : Measure Z) (V : Z → UnitTorusOperator) (u : UnitTorusL2) (z : Z) :=
  ⟪u,centeredColumn μ V z⟫_ℂ

theorem scalar_zero (μ : Measure Z) [IsProbabilityMeasure μ] (h : Observable D) :
    (∫ z, projected μ D unitVector z ∂μ) = 0 := by
  obtain ⟨B,hb⟩ := h.center_bound μ
  have hc : Integrable (centeredMode μ D) μ :=
    (integrable_const B).mono' (h.center_meas μ).aestronglyMeasurable
      (.of_forall fun z => by rw [Real.norm_eq_abs]; exact hb z)
  have he (z) : projected μ D unitVector z = (centeredMode μ D z:ℂ) := h.center_mode μ z
  have hi : Integrable (Kernel.constant D) μ := by
    refine (hc.add (integrable_const (∫ z, Kernel.constant D z ∂μ))).congr ?_
    exact .of_forall fun z => sub_add_cancel _ _
  simp_rw [he]
  rw [integral_complex_ofReal]
  unfold centeredMode
  rw [integral_sub hi (integrable_const _),
    integral_const,measureReal_univ_eq_one,one_smul,sub_self,Complex.ofReal_zero]

theorem projected_bound (μ : Measure Z) (h : Observable D) (u : UnitTorusL2) :
    ∃ B, CBound (projected μ D u) B := by
  obtain ⟨B,hB⟩ := h.column_bound μ
  refine ⟨‖u‖ * |B|,(innerSL ℂ u).measurable.comp (h.column_meas μ),by positivity,?_⟩
  exact fun z => (norm_inner_le_norm u (centeredColumn μ D z)).trans
    (mul_le_mul_of_nonneg_left ((hB z).trans (le_abs_self _)) (norm_nonneg _))

namespace Inputs
variable (h : Inputs V D a x)
include h

theorem projected_eq (μ : Measure Z) (u : UnitTorusL2) (z : Z) :
    projected μ D u z = Mixed.against (kernel a x) (Force.split V x u) volume z -
      Complex.ofReal (∫ w, Kernel.constant D w ∂μ) * ⟪u,unitVector⟫_ℂ := by
  rw [projected,centeredColumn,inner_sub_right,inner_smul_right,
    resolve_split h.split h.symm]

theorem charge_eq {X : Z → ℂ} {M : ℝ} (u : UnitTorusL2) (hx : CBound X M)
    (hu : (∫ z, projected μ D u z ∂μ) = 0) :
    (∫ z, projected μ D u z * X z ∂μ) = charge μ V a x u X := by
  obtain ⟨B,hB⟩ := kernel_bound a x
  obtain ⟨C,hC⟩ := h.mixed u
  exact hC.centered hB hx (h.projected_eq μ u) hu

theorem charge_int {X : Z → ℂ} {M : ℝ} (μ : Measure Z) [IsProbabilityMeasure μ]
    (u : UnitTorusL2) (hx : CBound X M) :
    Integrable (fun y => kernel a x y * covariance μ (fun z => Force.split V x u z y) X) volume := by
  obtain ⟨B,hB⟩ := kernel_bound a x
  obtain ⟨C,hC⟩ := h.mixed u
  have hi := (hB.product ((hC.weight hx).average μ)).integrable (μ := volume)
  have hj := (hB.product (hC.average μ)).integrable (μ := volume)
  refine (hi.sub (hj.mul_const (∫ z, X z ∂μ))).congr ?_
  refine .of_forall fun y => ?_
  change _ = kernel a x y * covariance μ (fun z => Force.split V x u z y) X
  rw [covariance,mul_sub,← mul_assoc]
  rfl

end Inputs
end Force
end Critical.Shield.Alarm.Mass
