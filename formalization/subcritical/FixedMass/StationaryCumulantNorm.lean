import FixedMass.PhysicalCumulantAnchoredNorm

/-! The normalized complete endpoint norm of any stationary source
equals its weighted norm in anchored relative coordinates. -/

open Filter Function MeasureTheory PAM4D
open scoped ENNReal FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem orderedAnchoredProfile_eq_relative {I : Type*} {n : ℕ}
    (F : (I → UnitTorus) → ℂ) (e : I ≃ Fin (n+1)) :
    orderedAnchoredProfile F (e.symm 0) (physicalOtherEndpointOrder e) =
      fun z ↦ F (Fin.cons 0 z ∘ e) := by
  funext z
  unfold orderedAnchoredProfile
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

theorem stationaryOrdinaryProfile_anchoredNorm_eq {r : ℝ} (hr : 0 < r)
    (k : ℕ) (e : Fin k × Bool ≃ Fin ((2*k-1)+1))
    (F : (Fin k × Bool → UnitTorus) → ℂ) (hF : Measurable F)
    (hSta : ∀ a z, F (fun j ↦ a+z j) = F z)
    (hI : Integrable (fun z ↦ uvScaledExteriorWeight r 8 z * ‖F (Fin.cons 0 z ∘ e)‖)) :
    aritySpatialScale r k * endpointAnchoredNorm r 8 F =
      ENNReal.ofReal (ordinaryCumulantNorm k r (fun z ↦ F (Fin.cons 0 z ∘ e))) := by
  have hEq := orderedAnchoredProfile_eq_relative F e
  have h := endpointAnchoredNorm_eq_uvWeightedL1 hr 8 F hF hSta (e.symm 0) (physicalOtherEndpointOrder e)
    (by simpa only [hEq] using hI)
  rw [h,hEq]
  unfold aritySpatialScale ordinaryCumulantNorm scaledCumulantNorm uvWeightedL1
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _),
    ← Real.rpow_intCast r (4-2*(k : ℤ))]
  push_cast <;> rfl

end FixedMass

