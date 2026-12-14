import FixedMass.PhysicalCovarianceAnchor
import FixedMass.PhysicalConnectorMassBound

/-! The mixed ordinary--marked contraction with the two internal
endpoints joined by the physical residual heat kernel. -/

open Filter Function MeasureTheory PAM4D
open scoped ENNReal FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000 in
theorem integral_physicalTwoSlot_connector_eq_anchored {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {t M : ℝ} (ht : 0 < t) (hM : 0 ≤ M)
    (V : Fin 2 → Ω → UnitTorusOperator)
    (hV : ∀ i f, Measurable (fun ω ↦ V i ω f)) (hBound : ∀ i ω, ‖V i ω‖ ≤ M)
    (hSta : ∀ a z, physicalHeatCumulant P ht V ((a+·) ∘ z) = physicalHeatCumulant P ht V z)
    (H : UnitTorus → ℂ) (hH : Measurable H) {D : ℝ} (hD : 0 ≤ D) (hHb : ∀ u, ‖H u‖ ≤ D) :
    (∫ x, H (x (0,true)-x (1,false)) * physicalHeatCumulant P ht V x) =
      ∫ z, H (z 0-z 1) * physicalRelativeCumulant P ht V coarseCovarianceOrder z := by
  let e := coarseCovarianceOrder
  let E := MeasurableEquiv.piCongrLeft (fun _ : Fin 2 × Bool ↦ UnitTorus) e.symm
  have hE := volume_measurePreserving_piCongrLeft (fun _ : Fin 2 × Bool ↦ UnitTorus) e.symm
  have hEq (z : Fin 4 → UnitTorus) : E z = z ∘ e := by
    funext j
    have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin 2 × Bool ↦ UnitTorus) e.symm z (e j)
    simpa only [e.symm_apply_apply,Function.comp_apply] using h
  let G (x : Fin 2 × Bool → UnitTorus) :=
    H (x (0,true)-x (1,false))*physicalHeatCumulant P ht V x
  let F (z : Fin 4 → UnitTorus) := G (z ∘ e)
  obtain ⟨hC,B,hCb⟩ := physicalHeatCumulant_measurable_bounded P ht hM V hV hBound
  have hGm : Measurable G := (hH.comp ((measurable_pi_apply (0,true)).sub
    (measurable_pi_apply (1,false)))).mul hC
  have hGI : Integrable G := (integrable_const (D*B)).mono' hGm.aestronglyMeasurable (.of_forall fun x ↦ by
    dsimp only [G]
    rw [norm_mul]
    exact mul_le_mul (hHb _) (hCb _) (norm_nonneg _) hD)
  have hFI : Integrable F := by
    have h := (hE.integrable_comp_emb E.measurableEmbedding).mpr hGI
    change Integrable (fun z ↦ G (E z)) at h
    simpa only [hEq] using h
  have hFSta (a : UnitTorus) (z : Fin 4 → UnitTorus) : F (fun j ↦ a + z j) = F z := by
    change H ((a+z (e (0,true)))-(a+z (e (1,false)))) *
      physicalHeatCumulant P ht V ((a+·) ∘ (z ∘ e)) =
      H (z (e (0,true))-z (e (1,false))) * physicalHeatCumulant P ht V (z ∘ e)
    rw [hSta,add_sub_add_left_eq_sub]
  have h := stationaryKernel_anchored_mass (n := 3) 1 F hFI hFSta
  rw [one_pow,one_smul] at h
  have hFull := hE.integral_comp' G
  change (∫ z : Fin 4 → UnitTorus, G (E z)) = _ at hFull
  rw [show (fun z : Fin 4 → UnitTorus ↦ G (E z)) = F from
    funext fun z ↦ congrArg _ (hEq z)] at hFull
  calc
    (∫ x,G x) = (∫ z,F z) := hFull.symm
    _ = ∫ z : Fin 3 → UnitTorus, F (Fin.cons 0 z) := h
    _ = _ := rfl

end FixedMass

