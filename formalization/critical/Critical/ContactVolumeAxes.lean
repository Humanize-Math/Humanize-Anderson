import Critical.ContactVolumePhase
import Critical.AlarmForceFubini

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

theorem compare_axes {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {η : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure η]
    {F G H : X × Y → ℝ} (hf : Integrable F (μ.prod η)) (hg : Integrable G (μ.prod η))
    (hh : Integrable H (μ.prod η))
    (ha : ∀ b, (∫ a, F (a,b) ∂μ) ≤ ∫ a, G (a,b) ∂μ)
    (hb : ∀ a, (∫ b, G (a,b) ∂η) ≤ ∫ b, H (a,b) ∂η) :
    (∫ p, F p ∂μ.prod η) ≤ ∫ p, H p ∂μ.prod η := by
  apply le_trans (b := ∫ p, G p ∂μ.prod η)
  · rw [integral_prod_symm _ hf,integral_prod_symm _ hg]
    exact integral_mono hf.integral_prod_right hg.integral_prod_right ha
  · rw [integral_prod _ hg,integral_prod _ hh]
    exact integral_mono hg.integral_prod_left hh.integral_prod_left hb

variable {p q : UnitTorus → UnitTorusL2}

def Decreases (p q : UnitTorus → UnitTorusL2) :=
  ∀ f : UnitTorusL2, (∫ x, ‖⟪p x,f⟫_ℂ‖) ≤ ∫ x, ‖⟪q x,f⟫_ℂ‖

theorem swap (hp : Continuous p) (hq : Continuous q) (h : Decreases p q)
    (F : UnitTorusL2 → UnitTorusL2 → ℂ)
    (hF : ∀ a b : UnitTorus → UnitTorusL2, Continuous a → Continuous b →
      Continuous (fun z : Edge => F (a z.1) (b z.2)))
    (hl : ∀ g, ∃ u : UnitTorusL2, ∀ f, ‖F f g‖ = ‖⟪f,u⟫_ℂ‖)
    (hr : ∀ f, ∃ u : UnitTorusL2, ∀ g, ‖F f g‖ = ‖⟪g,u⟫_ℂ‖) :
    (∫ z, ‖F (p z.1) (p z.2)‖ ∂ρ) ≤ ∫ z, ‖F (q z.1) (q z.2)‖ ∂ρ := by
  have hi {a b : UnitTorus → UnitTorusL2} (ha : Continuous a) (hb : Continuous b) :
      Integrable (fun z : Edge => ‖F (a z.1) (b z.2)‖) ρ :=
    (hF _ _ ha hb).norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  apply compare_axes (hi hp hp) (hi hq hp) (hi hq hq)
  · intro b
    obtain ⟨u,hu⟩ := hl (p b)
    simp_rw [hu]
    exact h u
  · intro a
    obtain ⟨u,hu⟩ := hr (q a)
    simp_rw [hu]
    exact h u

end HeatBudget
end Critical.Trajectory.FirstContact.Contact
