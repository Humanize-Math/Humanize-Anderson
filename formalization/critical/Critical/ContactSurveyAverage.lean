import Critical.ContactSurveySchur

/-! Take the average in the strong operator sense and evaluate
its heat kernel without requiring operator-norm measurability. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Contact.HeatBudget
open PAM4D FixedMass MeasureTheory Modes Readout Shield.Alarm.Mass Shield.Alarm.Mass.Force
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 440000

local notation "ν" => (volume : Measure UnitTorus)
local notation "ρ" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))
variable {Z : Type} [MeasurableSpace Z] {V : Z → UnitTorusOperator}
  (μ : Measure Z) [IsProbabilityMeasure μ] {x : ℝ}

namespace Controlled
variable (h : Controlled V)
include h

theorem avg_exists :
    ∃ U : UnitTorusOperator, ∀ f g, ⟪f,U g⟫_ℂ = ∫ z, ⟪f,V z g⟫_ℂ ∂μ := by
  obtain ⟨B,hB,hb⟩ := h.bound
  have hi (g) : Integrable (fun z => V z g) μ :=
    (integrable_const (B*‖g‖)).mono' (h.meas g).aestronglyMeasurable (.of_forall fun z => hb z g)
  let A : UnitTorusL2 →ₗ[ℂ] UnitTorusL2 :=
    { toFun := fun g => ∫ z, V z g ∂μ
      map_add' := fun f g => by simp only [map_add,integral_add (hi f) (hi g)]
      map_smul' := fun c g => by simp only [map_smul,integral_smul,RingHom.id_apply] }
  have ha (g) : ‖A g‖ ≤ B*‖g‖ := by
    refine (norm_integral_le_of_norm_le (integrable_const (B*‖g‖))
      (.of_forall fun z => hb z g)).trans_eq ?_
    rw [integral_const,measureReal_univ_eq_one,one_smul]
  refine ⟨A.mkContinuous B ha,fun f g => ?_⟩
  change ⟪f,∫ z, V z g ∂μ⟫_ℂ = _
  rw [← integral_inner (hi g)]

theorem avg_bound (hs : Stationary μ V x) :
    ∃ U : UnitTorusOperator, (∀ f g, ⟪f,U g⟫_ℂ = ∫ z, ⟪f,V z g⟫_ℂ ∂μ) ∧
      ‖torusFourierHeat _ (peeling x).le * U * torusFourierHeat _ (peeling x).le‖ ≤
        ∫ z, ‖tensor (I := Fin 1) μ V x z‖ := by
  obtain ⟨U,hU⟩ := h.avg_exists μ
  have he (z : Ends (Fin 1)) :
      physicalHeatSmoothedKernel (peeling x) U (z (0,false),z (0,true)) = tensor μ V x z := by
    rw [tensor,physicalHeatCumulant,uvOrderedCumulant_fin_one]
    exact hU _ _
  have ht (a p q : UnitTorus) : physicalHeatSmoothedKernel (peeling x) U (p+a,q+a) =
      physicalHeatSmoothedKernel (peeling x) U (p,q) := by
    let z : Ends (Fin 1) := fun i => if i.2 then q else p
    exact (he (fun i => z i+a)).trans ((hs 1 a z).trans (he z).symm)
  refine ⟨U,hU,(stationary_op (peeling x) U ht).trans_eq ?_⟩
  rw [← first_eq]
  exact integral_congr_ae (.of_forall fun z => congrArg norm (hU _ _))

end Controlled
end Critical.Trajectory.FirstContact.Contact.HeatBudget
