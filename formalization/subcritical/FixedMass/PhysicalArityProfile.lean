import FixedMass.PhysicalCumulantMeasurability
import FixedMass.OrderedCumulantProductSplit
import PAM4D.EndpointNormReindex
import PAM4D.TaggedRootedCovariance

/-! The normalized ordinary cumulant profile depends on the number of
random operator slots. -/

open Function MeasureTheory PAM4D
open scoped ENNReal FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem physicalHeatCumulant_eq_of_time_eq {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (P : Measure Ω) {t u : ℝ} (ht : 0 < t) (hu : 0 < u) (h : t = u)
    (V : I → Ω → UnitTorusOperator) :
    physicalHeatCumulant P ht V = physicalHeatCumulant P hu V := by
  subst u
  rfl

set_option maxHeartbeats 850000 in
theorem physicalHeatCumulant_slot_reindex {Ω I J : Type*}
    [MeasurableSpace Ω] [Fintype I] [Fintype J] (P : Measure Ω)
    {t : ℝ} (ht : 0 < t) (V : Ω → UnitTorusOperator)
    (e : I ≃ J) (x : J × Bool → UnitTorus) :
    physicalHeatCumulant P ht (fun _ : I ↦ V) (x ∘ Equiv.prodCongr e (Equiv.refl Bool)) =
      physicalHeatCumulant P ht (fun _ : J ↦ V) x := by
  let X (j : J) (ω : Ω) := physicalHeatSmoothedKernel ht (V ω) (x (j,false),x (j,true))
  change uvOrderedCumulant P (X ∘ e) = uvOrderedCumulant P X
  exact uvOrderedCumulant_reindex (P := P) e X

def physicalArityProfile {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {t : ℝ} (ht : 0 < t) (V : Ω → UnitTorusOperator) (r : ℝ) (p k : ℕ) : ℝ≥0∞ :=
  aritySpatialScale r k * endpointAnchoredNorm r p
    (physicalHeatCumulant P ht (fun _ : Fin k ↦ V))

def ordinaryHierarchySlotSource {I : Type*} [Fintype I] (i : I) (q : ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  q (Fintype.card I+1) + ∑ J ∈ (hierarchyRemaining i).powerset,
    q (J.card+1)*q ((hierarchyRemaining i \ J).card+1)

set_option maxHeartbeats 850000 in
theorem physicalHeatCumulant_normalized_eq_arityProfile {Ω I : Type*} [MeasurableSpace Ω]
    [Fintype I] [Nonempty I] (P : Measure Ω) [IsFiniteMeasure P] {t : ℝ}
    (ht : 0 < t) (V : Ω → UnitTorusOperator) (hV : ∀ f, Measurable (fun ω ↦ V ω f))
    (hSta : ∀ a x, physicalHeatCumulant P ht (fun _ : I ↦ V) ((a+·) ∘ x) =
      physicalHeatCumulant P ht (fun _ : I ↦ V) x) (r : ℝ) (p k : ℕ)
    (hCard : Fintype.card I = k) :
    aritySpatialScale r k * endpointAnchoredNorm r p (physicalHeatCumulant P ht (fun _ : I ↦ V)) =
      physicalArityProfile P ht V r p k := by
  let e : I ≃ Fin k := (Fintype.equivFin I).trans (finCongr hCard)
  let E := Equiv.prodCongr e (Equiv.refl Bool)
  have he (z : Fin k × Bool → UnitTorus) :
      physicalHeatCumulant P ht (fun _ : Fin k ↦ V) z =
        physicalHeatCumulant P ht (fun _ : I ↦ V) (z ∘ E) :=
    (physicalHeatCumulant_slot_reindex P ht V e z).symm
  unfold physicalArityProfile
  rw [funext he]
  have hN := endpointAnchoredNorm_reindex (E (Classical.choice inferInstance,false)) E.symm r p
    (physicalHeatCumulant P ht (fun _ : I ↦ V))
    (measurable_physicalHeatCumulant P ht _ (fun _ ↦ hV)) hSta
  simpa only [Equiv.symm_symm] using congrArg (aritySpatialScale r k * ·) hN.symm

end FixedMass

