import PAM4D.WilsonCompleteWeightedTransport
import PAM4D.EndpointNormReindex

/-!
# Exact reduction of stationary transport to relative coordinates
-/

open Function MeasureTheory Finset
open scoped BigOperators Classical ENNReal

noncomputable section
namespace PAM4D

variable {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L

omit [Fact (0 < L)] in
theorem wilsonRelativeLift_of_stationary {n : ℕ} (F : (Fin (n + 1) → T) → ℂ)
    (hF : ∀ a z, F (fun j ↦ a + z j) = F z) :
    wilsonRelativeLift (fun z ↦ F (Fin.cons 0 z)) = F := by
  funext z
  have hEq : z = fun j ↦ z 0 + Fin.cons (α := fun _ ↦ T) 0 (fun k ↦ z k.succ - z 0) j := by
    funext j
    refine Fin.cases ?_ (fun _ ↦ ?_) j <;> simp [add_sub_cancel]
  exact (hF _ _).symm.trans (congrArg F hEq.symm)

theorem wilsonExteriorHeatTransport_reindex {I J : Type*} [Fintype I] [Fintype J] (e : I ≃ J) (t : ℝ)
    (F : (J → T) → ℂ) (z : I → T) :
    wilsonExteriorHeatTransport t (fun w : I → T ↦ F (w ∘ e.symm)) z =
      wilsonExteriorHeatTransport t F (z ∘ e.symm) := by
  let E := MeasurableEquiv.piCongrLeft (fun _ : J ↦ T) e
  have hE := volume_measurePreserving_piCongrLeft (fun _ : J ↦ T) e
  unfold wilsonExteriorHeatTransport
  rw [← hE.integral_comp']
  apply integral_congr_ae
  refine .of_forall fun w ↦ ?_
  have hC : E w = w ∘ e.symm := funext (endpointArray_reindex_apply e w)
  change wilsonExteriorHeatKernel t z w * F (w ∘ e.symm) =
    wilsonExteriorHeatKernel t (z ∘ e.symm) (E w) * F (E w)
  rw [hC]
  congr 1
  unfold wilsonExteriorHeatKernel
  exact (e.symm.prod_comp (fun j ↦ (compactTorusHeat4 L t (z j - w j) : ℂ))).symm

theorem wilsonExteriorHeatTransport_stationary {I : Type*} [Fintype I] (t : ℝ) (F : (I → T) → ℂ)
    (hF : ∀ a z, F (fun j ↦ a + z j) = F z) (a : T) (z : I → T) :
    wilsonExteriorHeatTransport t F (fun j ↦ a + z j) = wilsonExteriorHeatTransport t F z := by
  let e := MeasurableEquiv.addLeft (fun _ : I ↦ a)
  have he : MeasurePreserving e volume volume := volume_preserving_pi (fun _ ↦ measurePreserving_add_left volume a)
  unfold wilsonExteriorHeatTransport
  rw [← he.integral_comp']
  apply integral_congr_ae
  refine .of_forall fun w ↦ ?_
  change wilsonExteriorHeatKernel t (fun j ↦ a + z j) (fun j ↦ a + w j) *
    F (fun j ↦ a + w j) = _
  simp only [wilsonExteriorHeatKernel, hF, add_sub_add_left_eq_sub]

theorem endpointAnchoredNorm_relative_profile_at_fin {n : ℕ} {r : ℝ} (hr : 0 < r) (P : ℕ)
    (F : (Fin (n + 1) → T) → ℂ) (hFM : Measurable F) (hFC : Continuous F)
    (hFS : ∀ a z, F (fun j ↦ a + z j) = F z) :
    endpointAnchoredNorm r P F =
      ENNReal.ofReal (uvWeightedL1 volume (uvScaledExteriorWeight r P) (fun z ↦ F (Fin.cons 0 z))) := by
  have hMeas : Measurable (fun z : Fin n → T ↦ F (Fin.cons 0 z)) := by
    apply hFM.comp
    apply measurable_pi_lambda
    intro j
    refine Fin.cases ?_ (fun j ↦ ?_) j
    · simpa only [Fin.cons_zero] using measurable_const
    · simpa only [Fin.cons_succ] using measurable_pi_apply j
  have hCont : Continuous (fun z : Fin n → T ↦ F (Fin.cons 0 z)) := by
    apply hFC.comp
    apply continuous_pi
    intro j
    refine Fin.cases ?_ (fun j ↦ ?_) j
    · simpa only [Fin.cons_zero] using continuous_const
    · simpa only [Fin.cons_succ] using continuous_apply j
  exact (congrArg (endpointAnchoredNorm r P) (wilsonRelativeLift_of_stationary F hFS).symm).trans
    (endpointAnchoredNorm_relativeLift hr P hMeas hCont)

end PAM4D
