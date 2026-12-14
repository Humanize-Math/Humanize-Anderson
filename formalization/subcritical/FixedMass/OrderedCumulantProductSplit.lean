import PAM4D.MomentEnvelope
import PAM4D.CumulantHierarchy

/-! The product-slot splitting identity for actual scalar observations,
with each daughter written as an ordered cumulant on its own index set. -/

open Filter Function MeasureTheory PAM4D Set
open scoped Classical

noncomputable section
namespace FixedMass

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] (P : Measure Ω)

def oneRootOrderedCumulant (X : I → Ω → ℂ) (L : Ω → ℂ) (S : Finset I) : ℂ :=
  uvOrderedCumulant P (fun j : Option {i : I // i ∈ S} ↦ j.elim L (fun i ↦ X i.1))

def twoRootOrderedCumulant (X : I → Ω → ℂ) (L R : Ω → ℂ) (S : Finset I) : ℂ :=
  uvOrderedCumulant P (fun j : Option (Option {i : I // i ∈ S}) ↦
    j.elim L (fun k ↦ k.elim R (fun i ↦ X i.1)))

def orderedCumulantSplitSource (X : I → Ω → ℂ) (i : I) (L R : Ω → ℂ) : ℂ :=
  twoRootOrderedCumulant P X L R (hierarchyRemaining i) +
    ∑ S ∈ (hierarchyRemaining i).powerset,
      oneRootOrderedCumulant P X L S * oneRootOrderedCumulant P X R (hierarchyRemaining i \ S)

set_option maxHeartbeats 850000 in
theorem uvOrderedCumulant_update_mul_eq_split [IsProbabilityMeasure P]
    (X : I → Ω → ℂ) (L R : Ω → ℂ) (i : I) (hX : ∀ j, Measurable (X j))
    (hL : Measurable L) (hR : Measurable R)
    {B : ℝ} (hB : 0 ≤ B)
    (hXB : ∀ j ω, ‖X j ω‖ ≤ B) (hLB : ∀ ω, ‖L ω‖ ≤ B) (hRB : ∀ ω, ‖R ω‖ ≤ B) :
    uvOrderedCumulant P (Function.update X i (L*R)) =
      orderedCumulantSplitSource P X i L R := by
  let e (ω : Ω) : ℝ := 1+B
  have he (ω : Ω) : 1 ≤ e ω := le_add_of_nonneg_right hB
  have hePow (n : ℕ) : Integrable (fun ω ↦ e ω ^ n) P := integrable_const ((1+B)^n)
  let H := momentEnvelopeAlgebra e he
  let Z (j : I) : H := ⟨X j,hX j,B,hB,0,fun ω ↦ by simpa only [pow_zero,mul_one] using hXB j ω⟩
  let l : H := ⟨L,hL,B,hB,0,fun ω ↦ by simpa only [pow_zero,mul_one] using hLB ω⟩
  let r : H := ⟨R,hR,B,hB,0,fun ω ↦ by simpa only [pow_zero,mul_one] using hRB ω⟩
  let E : H →ₗ[ℂ] ℂ := momentEnvelopeExpectation hePow
  have hCoeff : (fun j ↦ (Function.update Z i (l*r) j).1) = Function.update X i (L*R) := by
    funext j
    by_cases hji : j = i
    · subst j
      simp only [Function.update_self]
      rfl
    · simp only [Function.update_of_ne hji]
      rfl
  have hOne (s : H) (f : Ω → ℂ) (hs : s.1 = f) (S : Finset I) :
      oneRootCumulant E s Z S = oneRootOrderedCumulant P X f S := by
    unfold oneRootCumulant oneRootOrderedCumulant
    rw [momentEnvelopeExpectation_cumulant hePow]
    congr 1
    funext j
    cases j
    · exact hs
    · rfl
  have hTwo (S : Finset I) :
      twoRootCumulant E l r Z S = twoRootOrderedCumulant P X L R S := by
    unfold twoRootCumulant twoRootOrderedCumulant
    rw [momentEnvelopeExpectation_cumulant hePow]
    congr 1
    funext j
    rcases j with _ | (_ | j) <;> rfl
  rw [← hCoeff,← momentEnvelopeExpectation_cumulant hePow]
  change finiteMomentCumulant E (Function.update Z i (l*r)) = _
  rw [finiteCumulant_updated_mul E (momentEnvelopeExpectation_one hePow)]
  unfold cumulantConnectorSource orderedCumulantSplitSource
  simp_rw [hTwo,hOne l L rfl,hOne r R rfl]

end FixedMass
