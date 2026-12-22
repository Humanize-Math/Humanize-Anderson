import Critical.ContactVolumeAxes

/-! Move the heat through both variables of a matrix element.
The other random entries are held fixed as scalar weights. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Contact
open PAM4D FixedMass MeasureTheory Modes Readout RealAxis RealAxis.HeatSymbol Stay Stay.Source
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 430000

open Shield.Alarm.Mass
open Stay.Source.EndpointKernel Shield.Alarm.Mass.Force
namespace HeatBudget

local notation "ν" => (volume : Measure UnitTorus)
local notation "ρ" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))

variable {Z : Type} [MeasurableSpace Z] {V : Z → UnitTorusOperator}
  (μ : Measure Z) [IsProbabilityMeasure μ] {B M J : ℝ} {X Y : Z → ℂ}
  {E : Type} [TopologicalSpace E] [CompactSpace E] [FirstCountableTopology E]
  {p q : UnitTorus → UnitTorusL2}

structure Controlled (V : Z → UnitTorusOperator) : Prop where
  meas : ∀ g, Measurable (fun z => V z g)
  bound : ∃ B, 0 ≤ B ∧ ∀ z g, ‖V z g‖ ≤ B*‖g‖
  symm : ∀ z f g, ⟪V z f,g⟫_ℂ = ⟪f,V z g⟫_ℂ

def probe (V : Z → UnitTorusOperator) (f g : UnitTorusL2) (z : Z) :=
  ⟪f,V z g⟫_ℂ

omit [CompactSpace E] in
theorem bounded_mean {F : E → Z → ℂ}
    (hb : ∃ A, ∀ e, CBound (F e) A) (hc : ∀ z, Continuous fun e => F e z) :
    Continuous fun e => ∫ z, F e z ∂μ := by
  obtain ⟨A,hA⟩ := hb
  apply continuous_of_dominated (bound := fun _ => A)
  · exact fun e => (hA e).meas.aestronglyMeasurable
  · exact fun e => .of_forall (hA e).size
  · exact integrable_const _
  · exact .of_forall hc

namespace Controlled
variable (h : Controlled V)
include h

theorem measured (f g : UnitTorusL2) : ∃ A, CBound (probe V f g) A := by
  obtain ⟨B,hB,hb⟩ := h.bound
  exact ⟨‖f‖*(B*‖g‖),(innerSL ℂ f).measurable.comp (h.meas g),by positivity,
    fun z => (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hb z g) (norm_nonneg _))⟩

omit [FirstCountableTopology E] in
theorem uniform {f g : E → UnitTorusL2} (hf : Continuous f) (hg : Continuous g) :
    ∃ A, ∀ e, CBound (probe V (f e) (g e)) A := by
  obtain ⟨B,hB,hb⟩ := h.bound
  obtain ⟨A,hA⟩ := (isCompact_range (hf.norm.mul (continuous_const.mul hg.norm :
    Continuous (fun e => B*‖g e‖)))).isBounded.exists_norm_le
  refine ⟨|A|,fun e => ⟨(innerSL ℂ _).measurable.comp (h.meas _),abs_nonneg _,fun z => ?_⟩⟩
  have he : ‖‖f e‖*(B*‖g e‖)‖ ≤ A := hA _ (Set.mem_range_self e)
  rw [Real.norm_of_nonneg (by positivity)] at he
  exact (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left (hb z _) (norm_nonneg _)).trans
    (he.trans (le_abs_self _)))

theorem weighted_integrable (hx : CBound X M) (g : UnitTorusL2) :
    Integrable (fun z => X z • V z g) μ := by
  obtain ⟨B,hB,hb⟩ := h.bound
  refine (integrable_const (M*(B*‖g‖))).mono'
    (hx.meas.aestronglyMeasurable.smul (h.meas g).aestronglyMeasurable)
    (.of_forall fun z => ?_)
  rw [norm_smul]
  exact mul_le_mul (hx.size z) (hb z _) (norm_nonneg _) hx.nonneg

end Controlled
end HeatBudget
end Critical.Trajectory.FirstContact.Contact
