import FixedMass.PhysicalHeatCumulantMass

/-! A translation-invariant kernel has the same section mass at
each exterior endpoint, equal to its full unit-torus mass. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000 in
theorem stationaryKernel_pair_section_mass (F : UnitTorus × UnitTorus → ℂ)
    (hF : Measurable F) {A : ℝ} (hB : ∀ z, ‖F z‖ ≤ A)
    (hS : ∀ a z, F (a+z.1,a+z.2) = F z) (u : UnitTorus) :
    let b := ∫ z,F z ∂(volume : Measure UnitTorus).prod volume
    (∫ x,F (x,u)) = b ∧ (∫ y,F (u,y)) = b := by
  intro b
  letI : IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩
  have hI : Integrable F ((volume : Measure UnitTorus).prod volume) :=
    (integrable_const A).mono' hF.aestronglyMeasurable (.of_forall hB)
  have hL (a : UnitTorus) : (∫ x,F (x,a)) = ∫ x,F (x,0) := by
    let E := MeasurableEquiv.addLeft a
    have hE : MeasurePreserving E (volume : Measure UnitTorus) volume := measurePreserving_add_left volume a
    have h := hE.integral_comp' (fun x ↦ F (x,a))
    change (∫ x,F (a+x,a)) = (∫ x,F (x,a)) at h
    have he (x : UnitTorus) : F (a+x,a) = F (x,0) := by simpa only [add_zero] using hS a (x,0)
    simpa only [he] using h.symm
  have hR (a : UnitTorus) : (∫ x,F (a,x)) = ∫ x,F (0,x) := by
    let E := MeasurableEquiv.addLeft a
    have hE : MeasurePreserving E (volume : Measure UnitTorus) volume := measurePreserving_add_left volume a
    have h := hE.integral_comp' (fun x ↦ F (a,x))
    change (∫ x,F (a,a+x)) = (∫ x,F (a,x)) at h
    have he (x : UnitTorus) : F (a,a+x) = F (0,x) := by simpa only [add_zero] using hS a (0,x)
    simpa only [he] using h.symm
  have hSwap : (∫ x : UnitTorus, ∫ y : UnitTorus,F (x,y)) = ∫ y : UnitTorus, ∫ x : UnitTorus,F (x,y) :=
    integral_integral_swap hI
  constructor
  · dsimp only [b]
    rw [hL,integral_prod F hI,hSwap]
    simp_rw [hL,integral_const,measureReal_univ_eq_one,one_smul]
  · dsimp only [b]
    rw [hR,integral_prod F hI]
    simp_rw [hR,integral_const,measureReal_univ_eq_one,one_smul]

end FixedMass

