import FixedMass.PhysicalCumulantMeasurability
import FixedMass.CumulantWeightedTransport
import PAM4D.EndpointProfileNorm

/-! Equality of the physical weighted relative norm and the complete
stationary anchored norm used by the endpoint estimates. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass ENNReal Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def physicalOtherEndpointOrder {I : Type*} {n : ℕ} (e : I ≃ Fin (n+1)) :
    Fin n ≃ OtherEndpoint (e.symm 0) :=
  Equiv.ofBijective (fun j ↦ ⟨e.symm j.succ, fun h ↦ Fin.succ_ne_zero j (e.symm.injective h)⟩) (by
    constructor
    · intro a b h
      exact Fin.succ_injective _ (e.symm.injective (congrArg Subtype.val h))
    · intro j
      have h : e j.1 ≠ 0 := by
        intro hz
        exact j.2 (e.injective (hz.trans (e.apply_symm_apply 0).symm))
      refine ⟨(e j.1).pred h,Subtype.ext ?_⟩
      change e.symm ((e j.1).pred h).succ = j.1
      rw [Fin.succ_pred, e.symm_apply_apply])

theorem orderedAnchoredProfile_physical_eq {Ω I : Type*}
    [MeasurableSpace Ω] [Fintype I] (P : Measure Ω) {t : ℝ} (ht : 0 < t)
    {n : ℕ} (V : I → Ω → UnitTorusOperator) (e : I × Bool ≃ Fin (n+1)) :
    orderedAnchoredProfile (physicalHeatCumulant P ht V) (e.symm 0) (physicalOtherEndpointOrder e) =
      physicalRelativeCumulant P ht V e := by
  funext z
  unfold orderedAnchoredProfile physicalRelativeCumulant
  congr 1
  funext j
  rw [← e.symm_apply_apply j]
  generalize e j = l
  refine Fin.cases ?_ (fun u ↦ ?_) l
  · simp only [fillEndpoint_self, Function.comp_apply, Equiv.apply_symm_apply, Fin.cons_zero]
  · simp only [Function.comp_apply,Equiv.apply_symm_apply,Fin.cons_succ]
    have h := (physicalOtherEndpointOrder e).symm_apply_apply u
    let w : OtherEndpoint (e.symm 0) :=
      ⟨e.symm u.succ, fun hx ↦ Fin.succ_ne_zero u (e.symm.injective hx)⟩
    change (physicalOtherEndpointOrder e).symm w = u at h
    exact (fillEndpoint_other (e.symm 0) 0 (fun j ↦ z ((physicalOtherEndpointOrder e).symm j)) w).trans
      (congrArg z h)

theorem physicalHeatCumulant_aritySpatialScale_mul_anchoredNorm_eq
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    {t r : ℝ} (ht : 0 < t) (hr : 0 < r) (k : ℕ) (V : Fin k → Ω → UnitTorusOperator)
    (e : Fin k × Bool ≃ Fin ((2*k-1)+1))
    (hV : ∀ i f, Measurable (fun ω ↦ V i ω f))
    (hSta : ∀ a z, physicalHeatCumulant P ht V (fun j ↦ a+z j) = physicalHeatCumulant P ht V z)
    (hI : Integrable (fun z ↦ uvScaledExteriorWeight r 8 z * ‖physicalRelativeCumulant P ht V e z‖)) :
    aritySpatialScale r k * endpointAnchoredNorm r 8 (physicalHeatCumulant P ht V) =
      ENNReal.ofReal (ordinaryCumulantNorm k r (physicalRelativeCumulant P ht V e)) := by
  have hEq := orderedAnchoredProfile_physical_eq P ht V e
  have h := endpointAnchoredNorm_eq_uvWeightedL1 hr 8 (physicalHeatCumulant P ht V)
    (measurable_physicalHeatCumulant P ht V hV) hSta (e.symm 0) (physicalOtherEndpointOrder e)
    (by simpa only [hEq] using hI)
  rw [h,hEq]
  unfold aritySpatialScale ordinaryCumulantNorm scaledCumulantNorm uvWeightedL1
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _),
    ← Real.rpow_intCast r (4-2*(k : ℤ))]
  push_cast <;> rfl

end FixedMass
