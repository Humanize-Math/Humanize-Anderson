import Critical.ContactVolumeControl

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

namespace Controlled
variable (h : Controlled V)
include h

theorem weighted (hx : CBound X M) (hp : Continuous p) (hq : Continuous q)
    (hu : Decreases p q) :
    (∫ a, ‖∫ z, probe V (p a.1) (p a.2) z * X z ∂μ‖ ∂ρ) ≤
      ∫ a, ‖∫ z, probe V (q a.1) (q a.2) z * X z ∂μ‖ ∂ρ := by
  refine swap hp hq hu (fun f g => ∫ z, probe V f g z * X z ∂μ) ?_ ?_ ?_
  · intro a b ha hb
    obtain ⟨A,hA⟩ := h.uniform (ha.comp (continuous_fst : Continuous (Prod.fst : Edge → UnitTorus)))
      (hb.comp continuous_snd)
    refine bounded_mean μ ⟨A*M,fun e => (hA e).product hx⟩ ?_
    intro z
    exact ((ha.comp continuous_fst).inner ((V z).continuous.comp (hb.comp
      continuous_snd))).mul continuous_const
  · intro g
    refine ⟨∫ z, X z • V z g ∂μ,fun f => ?_⟩
    rw [← integral_inner (h.weighted_integrable μ hx g)]
    simp only [probe,inner_smul_right,mul_comm]
  · intro f
    refine ⟨∫ z, conj (X z) • V z f ∂μ,fun g => ?_⟩
    rw [← integral_inner (h.weighted_integrable μ hx.conjugate f)]
    conv_lhs => rw [← Complex.norm_conj,← integral_conj]
    simp only [probe,map_mul,inner_smul_right,inner_conj_symm,h.symm,mul_comm]

theorem mean (hp : Continuous p) (hq : Continuous q) (hu : Decreases p q) :
    (∫ a, ‖∫ z, probe V (p a.1) (p a.2) z ∂μ‖ ∂ρ) ≤
      ∫ a, ‖∫ z, probe V (q a.1) (q a.2) z ∂μ‖ ∂ρ := by
  have hc : CBound (fun _ : Z => (1:ℂ)) 1 := ⟨measurable_const,zero_le_one,by simp⟩
  simpa only [mul_one] using h.weighted μ hc hp hq hu

end Controlled
end HeatBudget
end Critical.Trajectory.FirstContact.Contact
