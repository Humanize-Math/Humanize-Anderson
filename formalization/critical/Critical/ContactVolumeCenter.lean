import Critical.ContactVolumeCross

/-! Hermitian symmetry changes complex conjugation into an exchange of endpoints. -/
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


theorem both_centered (hx : CBound X M) (hy : CBound Y J) :
    (∫ z, (X z - ∫ w, X w ∂μ) * (Y z - ∫ w, Y w ∂μ) ∂μ) = covariance μ X Y := by
  let m := ∫ w, X w ∂μ
  let n := ∫ w, Y w ∂μ
  have he : (∫ z, Y z - n ∂μ) = 0 := by
    rw [integral_sub hy.integrable (integrable_const n),integral_const,
      measureReal_univ_eq_one,one_smul,sub_self]
  have hb := center_bound μ hy
  rw [center_pair μ hx hy]
  simp_rw [sub_mul]
  rw [integral_sub (hx.product hb).integrable (hb.integrable.const_mul m),integral_const_mul,
    he,mul_zero,sub_zero]

theorem Controlled.reverse (h : Controlled V) (w : Edge) (z : Z) :
    conj (sample V p w z) = sample V p w.swap z := by
  rw [sample,probe,inner_conj_symm,h.symm]
  rfl

theorem Controlled.centered (h : Controlled V) (a b : Edge) :
    let F := sample V p
    (∫ z, conj (F a z - ∫ w, F a w ∂μ) * (F b z - ∫ w, F b w ∂μ) ∂μ) =
      cross μ V p p (a.swap,b) := by
  simp only [map_sub,← integral_conj,h.reverse]
  exact both_centered μ (h.measured _ _).choose_spec (h.measured _ _).choose_spec

theorem exchange (F : Two → ℝ) :
    (∫ z, F (z.1.swap,z.2) ∂Measure.prod ρ ρ) = ∫ z, F z ∂Measure.prod ρ ρ := by
  let e : Two ≃ᵐ Two := MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl _)
  have he : MeasurePreserving e (Measure.prod ρ ρ) (Measure.prod ρ ρ) :=
    (show MeasurePreserving Prod.swap ρ ρ from Measure.measurePreserving_swap).prod (MeasurePreserving.id ρ)
  exact he.integral_comp' F

end HeatBudget
end Critical.Trajectory.FirstContact.Contact
