import FixedMass.PoissonTransferSpatial

/-! The reference resolvent in the Poisson comparison can depend on the
position of the insertion. Equality of marginal laws suffices for the
spatial average, while independence is used at each position. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance poissonReferenceSpatial_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 900000 in
theorem integral_expected_rareLocalTorusEnergy_le_of_const_marginal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E : Set UnitTorus} (hE : MeasurableSet E)
    (u : UnitTorus → Ω → UnitTorusL2) (u₀ : Ω → UnitTorusL2)
    (hu : Measurable (uncurry u)) (hu₀ : Measurable u₀)
    (hLaw : ∀ x, P.map (u x) = P.map u₀) {D : UnitTorus → Set Ω}
    (hD : MeasurableSet {z : UnitTorus × Ω | z.2 ∈ D z.1}) {q B : ℝ}
    (hq : 0 ≤ q) (hqD : ∀ x, P.real (D x) ≤ q) (hB : ∀ p, ‖u₀ p‖^2 ≤ B)
    (hInd : ∀ x, IndepFun ((D x).indicator (fun _ : Ω ↦ (1 : ℝ))) (u x) P) :
    (∫ x : UnitTorus, ∫ p,
      (D x).indicator (fun _ ↦ (1 : ℝ)) p * localTorusEnergy hE x (u x p) ∂P) ≤
      q * (volume : Measure UnitTorus).real E * B := by
  let R (x : UnitTorus) (p : Ω) := localTorusEnergy hE x (u x p)
  let R₀ (x : UnitTorus) (p : Ω) := localTorusEnergy hE x (u₀ p)
  let A (x : UnitTorus) (p : Ω) := (D x).indicator (fun _ ↦ (1 : ℝ)) p
  have hLocal (x : UnitTorus) : Measurable (localTorusEnergy hE x) := by
    let e (v : UnitTorusL2) := (x,v)
    have he : Measurable e := measurable_const.prodMk measurable_id
    change Measurable ((fun z : UnitTorus × UnitTorusL2 ↦ localTorusEnergy hE z.1 z.2) ∘ e)
    exact (measurable_localTorusEnergy hE).comp he
  have hP (x : UnitTorus) : Measurable (fun p : Ω ↦ (x,p)) := measurable_const.prodMk measurable_id
  have hU (x : UnitTorus) : Measurable (u x) := hu.comp (hP x)
  have hR (x : UnitTorus) : Measurable (R x) := (hLocal x).comp (hU x)
  have hDSlice (x : UnitTorus) : MeasurableSet (D x) := (hP x) hD
  have hEq (x : UnitTorus) : (∫ p, R x p ∂P) = ∫ p, R₀ x p ∂P := by
    have h₁ := integral_map (μ := P) (hU x).aemeasurable (hLocal x).aestronglyMeasurable
    have h₂ := integral_map (μ := P) hu₀.aemeasurable (hLocal x).aestronglyMeasurable
    rw [hLaw x] at h₁
    exact h₁.symm.trans h₂
  have hProduct (x : UnitTorus) :
      (∫ p, A x p*R x p ∂P) = P.real (D x)*(∫ p, R₀ x p ∂P) := by
    have hi : IndepFun (A x) (R x) P := (hInd x).comp measurable_id (hLocal x)
    have hA0 : 0 ≤ A x := fun p ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) p
    have hR0 : 0 ≤ R x := fun _ ↦ sq_nonneg _
    have hA : Measurable (A x) := measurable_const.indicator (hDSlice x)
    have hMul := hi.integral_mul_of_nonneg hA0 hR0 hA.aemeasurable (hR x).aemeasurable
    change (∫ p, A x p * R x p ∂P) = _ at hMul
    have hAI : (∫ p, A x p ∂P) = P.real (D x) := integral_indicator_one (hDSlice x)
    rw [hMul,hEq,hAI]
  have hR₀M : Measurable (uncurry R₀) := by
    let e (z : UnitTorus × Ω) := (z.1,u₀ z.2)
    have he : Measurable e := measurable_fst.prodMk (hu₀.comp measurable_snd)
    change Measurable ((fun z : UnitTorus × UnitTorusL2 ↦ localTorusEnergy hE z.1 z.2) ∘ e)
    exact (measurable_localTorusEnergy hE).comp he
  have hR₀ : Integrable (uncurry R₀) ((volume : Measure UnitTorus).prod P) :=
    (integrable_const B).mono' hR₀M.aestronglyMeasurable (by
      filter_upwards with z
      change ‖R₀ z.1 z.2‖ ≤ _
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact (localTorusEnergy_le hE z.1 (u₀ z.2)).trans (hB z.2))
  have hU₀ : Integrable (fun p ↦ ‖u₀ p‖^2) P :=
    (integrable_const B).mono' ((continuous_norm.pow 2).measurable.comp hu₀).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ by
        rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
        exact hB p)
  calc
    _ ≤ ∫ x : UnitTorus, q * (∫ p, R₀ x p ∂P) := by
      refine integral_mono_of_nonneg
        (Eventually.of_forall fun x ↦ integral_nonneg fun p ↦
          mul_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) p) (sq_nonneg _))
        (hR₀.integral_prod_left.const_mul q) (Eventually.of_forall fun x ↦ ?_)
      exact (hProduct x).trans_le (mul_le_mul_of_nonneg_right (hqD x) (integral_nonneg fun _ ↦ sq_nonneg _))
    _ = q * (volume : Measure UnitTorus).real E * (∫ p, ‖u₀ p‖^2 ∂P) := by
      rw [integral_const_mul,integral_expected_localTorusEnergy hE u₀ hu₀ hU₀,mul_assoc]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hq ENNReal.toReal_nonneg)
      simpa using integral_mono hU₀ (integrable_const B) hB

end FixedMass
