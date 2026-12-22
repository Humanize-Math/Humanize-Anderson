import Critical.ContactVolumeCross
import PAM4D.UVBinaryCumulant

/-! Use the indexing of the physical tensors without a change of normalization. -/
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


private def order : Fin 1 × Bool ≃ Fin 2 where
  toFun p := if p.2 then 1 else 0
  invFun j := (0,if j = 0 then false else true)
  left_inv := by
    rintro ⟨i,b⟩
    fin_cases i
    cases b <;> rfl
  right_inv := by intro j; fin_cases j <;> rfl

def waveAt (t : ℝ) : UnitTorus → UnitTorusL2 := physicalHeatVector (peeling t)

omit [IsProbabilityMeasure μ] in
theorem first_eq (V : Z → UnitTorusOperator) (t : ℝ) :
    (∫ a, ‖∫ z, sample V (waveAt t) a z ∂μ‖ ∂ρ) =
      ∫ z, ‖tensor (I := Fin 1) μ V t z‖ := by
  let E := MeasurableEquiv.piCongrLeft (fun _ : Fin 1 × Bool => UnitTorus) order.symm
  let D := MeasurableEquiv.piFinTwo (fun _ : Fin 2 => UnitTorus)
  have he := volume_measurePreserving_piCongrLeft (fun _ : Fin 1 × Bool => UnitTorus) order.symm
  have hd : MeasurePreserving D volume ρ :=
    measurePreserving_piFinTwo (fun _ : Fin 2 => (volume : Measure UnitTorus))
  have hi : MeasurePreserving (D.symm.trans E) ρ volume := he.comp (hd.symm D)
  refine Eq.trans ?_ (hi.integral_comp' (fun z => ‖tensor μ V t z‖))
  refine integral_congr_ae (.of_forall fun a => ?_)
  dsimp only [tensor,physicalHeatCumulant]
  rw [uvOrderedCumulant_fin_one]
  rfl

omit [IsProbabilityMeasure μ] in
theorem second_eq (V : Z → UnitTorusOperator) (t : ℝ) :
    (∫ a, ‖cross μ V (waveAt t) (waveAt t) a‖ ∂Measure.prod ρ ρ) =
      ∫ z, ‖tensor (I := Fin 2) μ V t z‖ := by
  let E := taggedCovarianceEndpointArrayEquiv4 (L := 1)
  have he : MeasurePreserving E (Measure.prod ρ ρ) volume :=
    taggedCovarianceEndpointArrayEquiv4_measurePreserving
  refine Eq.trans ?_ (he.integral_comp' (fun z => ‖tensor μ V t z‖))
  refine integral_congr_ae (.of_forall fun a => ?_)
  dsimp only [tensor,physicalHeatCumulant]
  rw [uvOrderedCumulant_two]
  rfl

end HeatBudget
end Critical.Trajectory.FirstContact.Contact
