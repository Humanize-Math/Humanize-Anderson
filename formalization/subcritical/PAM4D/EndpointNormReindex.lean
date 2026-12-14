import PAM4D.EndpointAnchoredNorm

/-!
# Complete stationary anchored norms under endpoint relabeling
-/

open Function MeasureTheory Set
open scoped Classical ENNReal

noncomputable section
namespace PAM4D

variable {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L

omit [Fact (0 < L)] in
theorem endpointArray_reindex_apply {I J : Type*} (e : I ≃ J) (z : I → T) (j : J) :
    MeasurableEquiv.piCongrLeft (fun _ : J ↦ T) e z j = z (e.symm j) := by
  have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ ↦ T) e z (e.symm j)
  simpa only [Equiv.apply_symm_apply] using h

/-- Relabeling every exterior coordinate preserves the actual stationary
anchored Haar norm. There is no cardinality dependent loss. -/
theorem endpointAnchoredNorm_reindex {I J : Type*} [Fintype I] [Fintype J] (i : I) (e : I ≃ J)
    (r : ℝ) (P : ℕ) (F : (J → T) → ℂ) (hF : Measurable F)
    (hFS : ∀ a z, F (fun j ↦ a + z j) = F z) :
    endpointAnchoredNorm r P (fun z : I → T ↦ F (z ∘ e.symm)) = endpointAnchoredNorm r P F := by
  let g (z : I → T) := F (z ∘ e.symm)
  let E := MeasurableEquiv.piCongrLeft (fun _ : J ↦ T) e
  have hE := volume_measurePreserving_piCongrLeft (fun _ : J ↦ T) e
  have hEval (z : I → T) : E z = z ∘ e.symm := funext (endpointArray_reindex_apply e z)
  have hg : Measurable g := hF.comp (measurable_pi_lambda _ fun j ↦ measurable_pi_apply (e.symm j))
  have hgS (a : T) (z : I → T) : g (fun j ↦ a + z j) = g z := hFS a (z ∘ e.symm)
  let W := (volume (Set.univ : Set T))
  have hW : W = ENNReal.ofReal (L ^ 4) := torusVolume4 L
  have hW₀ : W ≠ 0 := hW ▸ ne_of_gt (ENNReal.ofReal_pos.mpr (pow_pos (Fact.out : 0 < L) 4))
  have hWT : W ≠ ⊤ := hW ▸ ENNReal.ofReal_ne_top
  apply (ENNReal.mul_left_inj hW₀ hWT).mp
  change endpointAnchoredNorm r P g * volume (Set.univ : Set T) =
    endpointAnchoredNorm r P F * volume (Set.univ : Set T)
  rw [endpointAnchoredNorm_mul_volume r P g hg hgS i,
    endpointAnchoredNorm_mul_volume r P F hF hFS (e i)]
  let f (z : J → T) := endpointWeight r P z * ‖F z‖ₑ
  change _ = ∫⁻ z, f z
  rw [MeasurePreserving.lintegral_map_equiv f E hE]
  apply lintegral_congr
  intro z
  have hR : Set.range (E z) = Set.range z := by
    rw [hEval, Set.range_comp, e.symm.surjective.range_eq, Set.image_univ]
  change endpointWeight r P z * ‖g z‖ₑ = f (E z)
  unfold f endpointWeight
  rw [hR, hEval]

end PAM4D
