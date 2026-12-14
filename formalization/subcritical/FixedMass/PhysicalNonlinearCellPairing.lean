import FixedMass.PhysicalNonlinearFlowKernel

/-! Literal source-cell pairing of the ordinary nonlinear flow insertion. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def physicalNonlinearFlowCellPairing {Ω : Type*} {t : ℝ} (ht : 0 < t) (m r α : ℝ)
    (V : Ω → UnitTorusOperator) (ψ : C(UnitTorus × UnitTorus, ℝ)) (S : Set UnitTorus) (ω : Ω) : ℝ :=
  ∫ p in S ×ˢ univ, ψ p * physicalNonlinearFlowKernel ht m r α (V ω) p.1 p.2
    ∂(volume : Measure UnitTorus).prod volume

theorem measurable_physicalNonlinearFlowCellPairing {Ξ : Type*} [MeasurableSpace Ξ]
    {t : ℝ} (ht : 0 < t) (m r α : ℝ) (V : Ξ → UnitTorusOperator)
    (hV : ∀ f, Measurable (fun ω ↦ V ω f)) (ψ : C(UnitTorus × UnitTorus, ℝ)) (S : Set UnitTorus) :
    Measurable (physicalNonlinearFlowCellPairing ht m r α V ψ S) := by
  have h := (ψ.continuous.measurable.comp measurable_fst).mul
    (measurable_physicalNonlinearFlowKernel ht m r α V hV)
  exact h.stronglyMeasurable.integral_prod_left'
    (μ := ((volume : Measure UnitTorus).prod volume).restrict (S ×ˢ univ)) |>.measurable

end FixedMass
