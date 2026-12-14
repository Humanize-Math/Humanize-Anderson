import PAM4D.SpatialProfiles
import Mathlib.MeasureTheory.Integral.Pi

/-! Weighted volume control from relative-coordinate L¹ bounds.
A weight at the anchor can be a strip or any measurable collection
of cells. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal

noncomputable section
namespace FixedMass

theorem stationaryKernel_anchored_mass_weighted {n : ℕ} (L : ℝ) [Fact (0 < L)]
    (F : (Fin (n + 1) → PAMTorus L) → ℝ) (hF : Integrable F)
    (hStationary : ∀ a z, F (fun j ↦ a + z j) = F z)
    (w : PAMTorus L → ℝ) (hw : Measurable w) {B : ℝ}
    (hBound : ∀ x, ‖w x‖ ≤ B) :
    (∫ z, w (z 0) * F z) = (∫ x, w x) * ∫ z : Fin n → PAMTorus L, F (Fin.cons 0 z) := by
  let e : (Fin (n + 1) → PAMTorus L) ≃ᵐ (PAMTorus L × (Fin n → PAMTorus L)) :=
    MeasurableEquiv.piFinSuccAbove (fun _ ↦ PAMTorus L) 0
  have he : MeasurePreserving e.symm :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ PAMTorus L) 0).symm
  have heq (q : PAMTorus L × (Fin n → PAMTorus L)) : e.symm q = Fin.cons q.1 q.2 := by
    simp [e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Fin.insertNth_zero]
  let H (q : PAMTorus L × (Fin n → PAMTorus L)) := F (Fin.cons q.1 q.2)
  have hHI : Integrable H := by
    have h := (he.integrable_comp_emb e.symm.measurableEmbedding).2 hF
    change Integrable (fun q ↦ F (e.symm q)) at h
    simpa only [heq] using h
  let G (q : PAMTorus L × (Fin n → PAMTorus L)) := w q.1 * H q
  have hGI : Integrable G := by
    refine (hHI.norm.const_mul B).mono' ((hw.comp measurable_fst).aestronglyMeasurable.mul
      hHI.aestronglyMeasurable) (ae_of_all _ fun q ↦ ?_)
    rw [show ‖G q‖ = ‖w q.1‖ * ‖H q‖ by simp [G,norm_mul]]
    exact mul_le_mul_of_nonneg_right (hBound _) (norm_nonneg _)
  have hAnchor (a : PAMTorus L) :
      (∫ z : Fin n → PAMTorus L, F (Fin.cons a z)) = ∫ z : Fin n → PAMTorus L, F (Fin.cons 0 z) := by
    let c : Fin n → PAMTorus L := fun _ ↦ a
    let eC := MeasurableEquiv.addLeft c
    have hC : MeasurePreserving eC :=
      volume_preserving_pi (fun j ↦ measurePreserving_add_left volume (c j))
    have hShift := hC.integral_comp' (fun z : Fin n → PAMTorus L ↦ F (Fin.cons a z))
    change (∫ z, F (Fin.cons a (c+z))) = (∫ z, F (Fin.cons a z)) at hShift
    rw [← hShift]
    apply integral_congr_ae
    exact ae_of_all _ fun z ↦ by
      have hEq : Fin.cons a (c+z) = fun j ↦ a + (Fin.cons (α := fun _ ↦ PAMTorus L) 0 z) j := by
        funext j
        refine Fin.cases ?_ (fun _ ↦ ?_) j <;> simp [c]
      change F (Fin.cons a (c+z)) = F (Fin.cons 0 z)
      rw [hEq,hStationary]
  calc
    _ = ∫ q : PAMTorus L × (Fin n → PAMTorus L), w ((e.symm q) 0) * F (e.symm q) :=
      (he.integral_comp' (fun z ↦ w (z 0) * F z)).symm
    _ = ∫ q, G q := by simp only [heq,Fin.cons_zero,G,H]
    _ = ∫ x : PAMTorus L, ∫ z : Fin n → PAMTorus L, w x * F (Fin.cons x z) :=
      integral_prod G hGI
    _ = _ := by simp only [integral_const_mul,hAnchor,integral_mul_const]

end FixedMass
