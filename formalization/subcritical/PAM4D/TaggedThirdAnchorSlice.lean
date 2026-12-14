import PAM4D.WilsonDuhamelReindex
import PAM4D.EndpointNormReindex

/-! A selected anchored slice is bounded by the complete endpoint norm. -/

open Function MeasureTheory Set
open scoped Classical ENNReal

noncomputable section
namespace PAM4D

variable {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L

theorem endpointAnchoredSlice_reindex4 {I J : Type*} [Fintype I] [Fintype J] (i : I) (e : I ≃ J)
    (r : ℝ) (p : ℕ) (F : (J → T) → ℂ) (x : T) :
    endpointAnchoredSlice r p (fun z : I → T => F (z ∘ e.symm)) i x = endpointAnchoredSlice r p F (e i) x := by
  let e' : OtherEndpoint i ≃ OtherEndpoint (e i) := e.subtypeEquiv (fun j => e.injective.ne_iff.symm)
  let E := MeasurableEquiv.piCongrLeft (fun _ : OtherEndpoint (e i) => T) e'
  let G (z : OtherEndpoint (e i) → T) := endpointWeight r p (fillEndpoint (e i) x z)*‖F (fillEndpoint (e i) x z)‖ₑ
  have hE := volume_measurePreserving_piCongrLeft (fun _ : OtherEndpoint (e i) => T) e'
  change _ = ∫⁻ z, G z
  rw [MeasurePreserving.lintegral_map_equiv G E hE]
  apply lintegral_congr
  intro z
  have hFill : fillEndpoint i x z ∘ e.symm = fillEndpoint (e i) x (E z) := by
    funext j
    by_cases hj : j = e i
    · subst j
      simp only [comp_apply,Equiv.symm_apply_apply,fillEndpoint_self]
    · have hJ : e.symm j ≠ i := fun h => hj (by rw [← h,Equiv.apply_symm_apply])
      rw [comp_apply,fillEndpoint, dif_neg hJ,fillEndpoint,dif_neg hj]
      rw [endpointArray_reindex_apply]
      rfl
  have hWeight : endpointWeight r p (fillEndpoint i x z) = endpointWeight r p (fillEndpoint (e i) x (E z)) := by
    rw [← hFill]
    unfold endpointWeight
    rw [Set.range_comp,e.symm.surjective.range_eq,Set.image_univ]
  change _ * ‖F (fillEndpoint i x z ∘ e.symm)‖ₑ = G (E z)
  rw [hFill,hWeight]

theorem taggedEndpointAnchoredNorm_relativeProfile_le4 {n : ℕ} {J : Type*} [Fintype J]
    (e : Fin (n+1) ≃ J) (r : ℝ) (p : ℕ) (F : (J → T) → ℂ)
    (hF : Measurable (wilsonEndpointRelativeProfile e F)) :
    endpointAnchoredNorm r p (wilsonRelativeLift (wilsonEndpointRelativeProfile e F)) ≤ endpointAnchoredNorm r p F := by
  let f := wilsonEndpointRelativeProfile e F
  rw [endpointAnchoredNorm_eq_relative r p _ (wilsonRelativeLift_measurable hF) (wilsonRelativeLift_stationary f) 0,
    ← endpointAnchoredSlice_eq_relative r p _ (wilsonRelativeLift_measurable hF) (wilsonRelativeLift_stationary f) 0 0]
  have hf (z : OtherEndpoint (0 : Fin (n+1)) → T) :
      wilsonRelativeLift f (fillEndpoint 0 0 z) = F (fillEndpoint 0 0 z ∘ e.symm) := by
    unfold f wilsonRelativeLift wilsonEndpointRelativeProfile
    simp only [fillEndpoint_self,sub_zero]
    apply congrArg F
    apply congrArg (· ∘ e.symm)
    funext j
    refine Fin.cases ?_ (fun _ => ?_) j <;> simp
  calc
    _ = endpointAnchoredSlice r p (fun z : Fin (n+1) → T => F (z ∘ e.symm)) 0 0 := by
      unfold endpointAnchoredSlice
      exact lintegral_congr fun z => congrArg (fun w : ℂ => endpointWeight r p (fillEndpoint 0 0 z)*‖w‖ₑ) (hf z)
    _ = endpointAnchoredSlice r p F (e 0) 0 := endpointAnchoredSlice_reindex4 0 e r p F 0
    _ ≤ _ := endpointAnchoredSlice_le r p F (e 0) 0

end PAM4D
