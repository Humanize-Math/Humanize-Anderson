import FixedMass.PhysicalMarkedMeanUpwardNorm
import FixedMass.PhysicalArityProfile

/-! A mixed cumulant with one marked slot has the same normalized
anchored norm after changing its slot and endpoint labels. -/

open Function MeasureTheory PAM4D
open scoped FixedMass ENNReal Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def physicalOneMarkedSlots {Ω I : Type*} (V J : Ω → UnitTorusOperator) (j i : I) : Ω → UnitTorusOperator :=
  if i=j then J else V

def physicalMarkedArityProfile {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {t : ℝ} (ht : 0 < t) (V J : Ω → UnitTorusOperator) (r : ℝ) (p k : ℕ) : ℝ≥0∞ :=
  markedAritySpatialScale r k * endpointAnchoredNorm r p
    (physicalHeatCumulant P ht (fun i : Fin k => if i.val=0 then J else V))

theorem physicalHeatCumulant_slots_reindex {Ω I J : Type*}
    [MeasurableSpace Ω] [Fintype I] [Fintype J] (P : Measure Ω)
    {t : ℝ} (ht : 0 < t) (V : J → Ω → UnitTorusOperator)
    (e : I ≃ J) (x : J × Bool → UnitTorus) :
    physicalHeatCumulant P ht (V ∘ e) (x ∘ Equiv.prodCongr e (Equiv.refl Bool)) =
      physicalHeatCumulant P ht V x := by
  let F (i : J) (ω : Ω) := physicalHeatSmoothedKernel ht (V i ω) (x (i,false),x (i,true))
  change uvOrderedCumulant P (F ∘ e) = uvOrderedCumulant P F
  exact uvOrderedCumulant_reindex (P := P) e F

set_option maxHeartbeats 1300000 in
theorem physicalHeatCumulant_normalized_eq_markedArityProfile {Ω I : Type*} [MeasurableSpace Ω]
    [Fintype I] (P : Measure Ω) [IsFiniteMeasure P] {t r : ℝ}
    (ht : 0 < t) (V J : Ω → UnitTorusOperator) (j : I) (p k : ℕ)
    (hCard : Fintype.card I = k)
    (hV : ∀ f, Measurable (fun ω => V ω f)) (hJ : ∀ f, Measurable (fun ω => J ω f)) :
    let F := physicalOneMarkedSlots V J j
    (∀ a x, physicalHeatCumulant P ht F ((a+·) ∘ x) = physicalHeatCumulant P ht F x) →
    markedAritySpatialScale r k*endpointAnchoredNorm r p (physicalHeatCumulant P ht F) =
      physicalMarkedArityProfile P ht V J r p k := by
  intro F hS
  let e₀ : I ≃ Fin k := (Fintype.equivFin I).trans (finCongr hCard)
  have hk : 0 < k := (Nat.zero_le (e₀ j).val).trans_lt (e₀ j).isLt
  let e := e₀.trans (Equiv.swap (e₀ j) (⟨0,hk⟩ : Fin k))
  let E := e.prodCongr (Equiv.refl Bool)
  let G (i : Fin k) := if i.val=0 then J else V
  have hZero : e j = ⟨0,hk⟩ := by simp [e]
  have hEq : G ∘ e = F := by
    funext i
    have h : (e i).val=0 ↔ i=j := by
      constructor
      · intro hi
        exact e.injective ((Fin.ext hi).trans hZero.symm)
      · rintro rfl
        exact congrArg Fin.val hZero
    simp only [Function.comp_apply,G,F,physicalOneMarkedSlots,h]
  have hReindex (z : Fin k × Bool → UnitTorus) :
      physicalHeatCumulant P ht G z = physicalHeatCumulant P ht F (z ∘ E) := by
    have h := physicalHeatCumulant_slots_reindex P ht G e z
    rw [hEq] at h
    exact h.symm
  have hF (i : I) (f : UnitTorusL2) : Measurable (fun ω => F i ω f) := by
    by_cases h : i=j
    · simpa only [F,physicalOneMarkedSlots,h,if_true] using hJ f
    · simpa only [F,physicalOneMarkedSlots,h,if_false] using hV f
  have hN := endpointAnchoredNorm_reindex (E (j,false)) E.symm r p (physicalHeatCumulant P ht F)
    (measurable_physicalHeatCumulant P ht F hF) hS
  change _ = markedAritySpatialScale r k*endpointAnchoredNorm r p (physicalHeatCumulant P ht G)
  rw [funext hReindex]
  simpa only [Equiv.symm_symm] using congrArg (markedAritySpatialScale r k*·) hN.symm

end FixedMass
