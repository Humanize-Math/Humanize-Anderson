import FixedMass.PhysicalMarkedArityProfile
import FixedMass.PhysicalMixedDaughters

/-! Upward and binary mixed daughters have the canonical marked
profile whenever their physical slots contain exactly one response. -/

open Function MeasureTheory PAM4D
open scoped FixedMass ENNReal Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1200000 in
theorem physicalMarkedUpwardDaughter_profile_eq {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (P : Measure Ω) [IsFiniteMeasure P] {t r : ℝ} (ht : 0 < t)
    (U : I → Ω → UnitTorusOperator) (A B V J : Ω → UnitTorusOperator) (i : I)
    (j : Option (Option {k : I // k ∈ hierarchyRemaining i})) (p k : ℕ)
    (hCard : Fintype.card (Option (Option {k : I // k ∈ hierarchyRemaining i})) = k)
    (hV : ∀ f, Measurable (fun ω => V ω f)) (hJ : ∀ f, Measurable (fun ω => J ω f))
    (hSlots : physicalMixedUpwardSlots U A B i = physicalOneMarkedSlots V J j)
    (hS : ∀ a x, physicalHeatCumulant P ht (physicalOneMarkedSlots V J j) ((a+·) ∘ x) =
      physicalHeatCumulant P ht (physicalOneMarkedSlots V J j) x) :
    markedAritySpatialScale r k*endpointAnchoredNorm r p (physicalMixedUpwardDaughter P ht U A B i) =
      physicalMarkedArityProfile P ht V J r p k := by
  let F := physicalOneMarkedSlots V J j
  let G := physicalHeatCumulant P ht F
  let e := upwardEndpointEquiv i
  have hF (q : Option (Option {k : I // k ∈ hierarchyRemaining i})) (f : UnitTorusL2) :
      Measurable (fun ω => F q ω f) := by
    by_cases h : q=j
    · simpa only [F,physicalOneMarkedSlots,h,if_true] using hJ f
    · simpa only [F,physicalOneMarkedSlots,h,if_false] using hV f
  have hD : physicalMixedUpwardDaughter P ht U A B i = fun x => G (x ∘ e) := by
    funext x
    simp only [physicalMixedUpwardDaughter,hSlots,G,F,e]
  rw [hD]
  have hN := endpointAnchoredNorm_reindex none e.symm r p G
    (measurable_physicalHeatCumulant P ht F hF) hS
  rw [show endpointAnchoredNorm r p (fun x => G (x ∘ e)) = endpointAnchoredNorm r p G from hN]
  exact physicalHeatCumulant_normalized_eq_markedArityProfile P ht V J j p k hCard hV hJ hS

set_option maxHeartbeats 1200000 in
theorem physicalMarkedBinaryDaughter_profile_eq {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (P : Measure Ω) [IsFiniteMeasure P] {t r : ℝ} (ht : 0 < t)
    (U : I → Ω → UnitTorusOperator) (A V J : Ω → UnitTorusOperator) (o : Bool)
    (j : Option I) (p k : ℕ) (hCard : Fintype.card (Option I) = k)
    (hV : ∀ f, Measurable (fun ω => V ω f)) (hJ : ∀ f, Measurable (fun ω => J ω f))
    (hSlots : physicalMixedBinarySlots U A = physicalOneMarkedSlots V J j)
    (hS : ∀ a x, physicalHeatCumulant P ht (physicalOneMarkedSlots V J j) ((a+·) ∘ x) =
      physicalHeatCumulant P ht (physicalOneMarkedSlots V J j) x) :
    markedAritySpatialScale r k*endpointAnchoredNorm r p (physicalMixedBinaryDaughter P ht U A o) =
      physicalMarkedArityProfile P ht V J r p k := by
  let F := physicalOneMarkedSlots V J j
  let G := physicalHeatCumulant P ht F
  let e := binaryDaughterEndpointEquiv (J := I) o
  have hF (q : Option I) (f : UnitTorusL2) : Measurable (fun ω => F q ω f) := by
    by_cases h : q=j
    · simpa only [F,physicalOneMarkedSlots,h,if_true] using hJ f
    · simpa only [F,physicalOneMarkedSlots,h,if_false] using hV f
  have hD : physicalMixedBinaryDaughter P ht U A o = fun x => G (x ∘ e) := by
    funext x
    simp only [physicalMixedBinaryDaughter,hSlots,G,F,e]
  rw [hD]
  have hN := endpointAnchoredNorm_reindex none e.symm r p G
    (measurable_physicalHeatCumulant P ht F hF) hS
  rw [show endpointAnchoredNorm r p (fun x => G (x ∘ e)) = endpointAnchoredNorm r p G from hN]
  exact physicalHeatCumulant_normalized_eq_markedArityProfile P ht V J j p k hCard hV hJ hS

theorem physicalOrdinaryMixedBinaryDaughter_eq {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (P : Measure Ω) {t : ℝ} (ht : 0 < t) (U : I → Ω → UnitTorusOperator)
    (A : Ω → UnitTorusOperator) (o : Bool) (hU : ∀ i, U i=A) :
    physicalMixedBinaryDaughter P ht U A o = physicalBinaryDaughter (J := I) P ht A o := by
  have h : physicalMixedBinarySlots U A = fun _ => A := by
    funext q
    cases q with
    | none => rfl
    | some q => exact hU q
  funext x
  simp only [physicalMixedBinaryDaughter,physicalBinaryDaughter,h]

theorem physicalOrdinaryBinaryDaughter_profile_eq {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (P : Measure Ω) [IsFiniteMeasure P] {t r : ℝ} (ht : 0 < t)
    (A : Ω → UnitTorusOperator) (o : Bool) (p k : ℕ) (hCard : Fintype.card (Option I) = k)
    (hA : ∀ f, Measurable (fun ω => A ω f))
    (hS : ∀ a x, physicalHeatCumulant P ht (fun _ : Option I => A) ((a+·) ∘ x) =
      physicalHeatCumulant P ht (fun _ : Option I => A) x) :
    aritySpatialScale r k*endpointAnchoredNorm r p (physicalBinaryDaughter (J := I) P ht A o) =
      physicalArityProfile P ht A r p k := by
  let F := physicalHeatCumulant P ht (fun _ : Option I => A)
  let e := binaryDaughterEndpointEquiv (J := I) o
  have hN := endpointAnchoredNorm_reindex none e.symm r p F
    (measurable_physicalHeatCumulant P ht _ (fun _ => hA)) hS
  change aritySpatialScale r k*endpointAnchoredNorm r p (fun x => F (x ∘ e)) = _
  rw [show endpointAnchoredNorm r p (fun x => F (x ∘ e)) = endpointAnchoredNorm r p F from hN]
  exact physicalHeatCumulant_normalized_eq_arityProfile P ht A hA hS r p k hCard

end FixedMass
