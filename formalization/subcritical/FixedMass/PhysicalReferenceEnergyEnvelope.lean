import FixedMass.PhysicalReferenceCandidateInverse
import FixedMass.PhysicalInverseLocalScale

/-! The physical local reference energy is a measurable observable
bounded by the absorbed resolvent estimate. -/

open Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal FixedMass InnerProductSpace NNReal

noncomputable section
namespace FixedMass

local instance physicalReferenceEnergyEnvelope_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem norm_restrictedTorusL2_le_global (E : Set UnitTorus) (hE : MeasurableSet E)
    (f : UnitTorusL2) : ‖restrictedTorusL2 E hE f‖ ≤ ‖f‖ := by
  have h : ⇑(restrictedTorusL2 E hE f) =ᵐ[(volume : Measure UnitTorus)] E.indicator f :=
    MemLp.coeFn_toLp _
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [h] with y hy
  by_cases h : y ∈ E <;> simp [hy,h]

theorem measurable_restrictedTorusL2_fixed (E : Set UnitTorus) (hE : MeasurableSet E) :
    Measurable (restrictedTorusL2 E hE) := by
  let a := E.indicator (fun _ : UnitTorus ↦ (1 : ℂ))
  have hA : Measurable a := measurable_const.indicator hE
  have hB (x : UnitTorus) : ‖a x‖ ≤ 1 := by by_cases hx : x ∈ E <;> simp [a,hx]
  let M := boundedTorusMultiplication hA.aestronglyMeasurable (ae_of_all _ hB)
  have hEq : restrictedTorusL2 E hE = M := by
    funext f
    apply Lp.ext
    have hR : ⇑(restrictedTorusL2 E hE f) =ᵐ[(volume : Measure UnitTorus)] E.indicator f := MemLp.coeFn_toLp _
    filter_upwards [hR,boundedTorusMultiplication_coe hA.aestronglyMeasurable (ae_of_all _ hB) f]
      with x hx hM
    rw [hx,show M f x = a x*f x from hM]
    by_cases h : x ∈ E <;> simp [a,h]
  rw [hEq]
  exact M.continuous.measurable

theorem measurable_localResolventEnergy_of_apply
    {Ω : Type*} [MeasurableSpace Ω] (E : Set UnitTorus) (hE : MeasurableSet E)
    (r : ℝ) (R : Ω → UnitTorusOperator) (f : UnitTorusL2)
    (hR : Measurable (fun p ↦ R p f)) :
    Measurable (fun p ↦ localResolventEnergy E hE r (R p) f) :=
  (((measurable_restrictedTorusL2_fixed E hE).comp hR).norm.pow_const 2).add measurable_const

theorem localResolventEnergy_terminalShiftedInverse_le
    (m : ℝ) (hm : 0 < m) {σ : ℝ} (hσ : 0 < σ)
    (U : UnitTorusOperator) (hU : ∀ u v, ⟪U u,v⟫_ℂ = ⟪u,U v⟫_ℂ)
    (E : Set UnitTorus) (hE : MeasurableSet E) (r : ℝ) (f : UnitTorusL2) :
    localResolventEnergy E hE r (terminalShiftedInverse m hm σ U) f ≤
      ((σ^2)⁻¹+r^4)*‖f‖^2 := by
  let R := terminalShiftedInverse m hm σ U
  have hR₀ : ‖restrictedTorusL2 E hE (R f)‖ ≤ ‖R f‖ := norm_restrictedTorusL2_le_global E hE _
  have hR₁ : ‖R f‖ ≤ σ⁻¹*‖f‖ :=
    (R.le_opNorm f).trans (mul_le_mul_of_nonneg_right
      (norm_terminalShiftedInverse_le_absorption m hm hσ U hU) (norm_nonneg _))
  have hF := norm_restrictedTorusL2_le_global E hE f
  calc
    _ ≤ (σ⁻¹*‖f‖)^2+r^4*‖f‖^2 :=
      add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hR₀.trans hR₁) 2)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hF 2) (by positivity))
    _ = _ := by rw [mul_pow,inv_pow]; ring

end FixedMass
