import PAM4D.WilsonPhysicalWeightedDuhamel

/-!
# Relative profile of a relabeled full endpoint Duhamel identity
-/

open Function MeasureTheory Set
open scoped Classical

noncomputable section
namespace PAM4D

variable {L : ℝ} [Fact (0 < L)] {n : ℕ} {J : Type*} [Fintype J]
local notation "T" => PAMTorus L
local notation "V" => (Fin n → T)
local notation "Z" => (Fin (n + 1) → T)

/-- Choose the first endpoint as the common origin after relabeling. -/
def wilsonEndpointRelativeProfile (e : Fin (n + 1) ≃ J) (F : (J → T) → ℂ) (z : V) : ℂ :=
  F (Fin.cons 0 z ∘ e.symm)

omit [Fact (0 < L)] [Fintype J] in
theorem wilsonEndpointRelativeProfile_continuous (e : Fin (n + 1) ≃ J) {F : (J → T) → ℂ}
    (hF : Continuous F) : Continuous (wilsonEndpointRelativeProfile e F) := by
  have hC : Continuous (fun z : Z ↦ z ∘ e.symm) := continuous_pi fun i ↦ continuous_apply (e.symm i)
  exact hF.comp (hC.comp wilsonRelativeAnchor_continuous)

omit [Fact (0 < L)] [Fintype J] in
theorem wilsonEndpointRelativeProfile_even (e : Fin (n + 1) ≃ J) {F : (J → T) → ℂ}
    (hF : ∀ z, F (-z) = F z) (z : V) :
    wilsonEndpointRelativeProfile e F (-z) = wilsonEndpointRelativeProfile e F z := by
  have hEq : (Fin.cons 0 (-z) : Z) = -Fin.cons 0 z := by
    funext j
    refine Fin.cases ?_ (fun _ ↦ ?_) j <;> simp
  change F (Fin.cons 0 (-z) ∘ e.symm) = _
  rw [hEq]
  exact hF (Fin.cons 0 z ∘ e.symm)

omit [Fact (0 < L)] [Fintype J] in
theorem wilsonEndpointRelativeProfile_lift_eq (e : Fin (n + 1) ≃ J) {F : (J → T) → ℂ}
    (hF : ∀ a z, F (fun j ↦ a + z j) = F z) :
    wilsonRelativeLift (wilsonEndpointRelativeProfile e F) = fun z : Z ↦ F (z ∘ e.symm) :=
  wilsonRelativeLift_of_stationary (fun z : Z ↦ F (z ∘ e.symm)) (fun a z ↦ hF a (z ∘ e.symm))

set_option maxHeartbeats 850000 in
theorem wilsonRelativeDuhamel_reindex (e : Fin (n + 1) ≃ J) (t : ℝ) (a : ℝ → ℝ)
    (F₀ F₁ : (J → T) → ℂ) (D : ℝ → (J → T) → ℂ)
    (hF₀ : ∀ b z, F₀ (fun j ↦ b + z j) = F₀ z) (hF₁ : ∀ b z, F₁ (fun j ↦ b + z j) = F₁ z)
    (hD : ∀ v ∈ Ioo 0 t, ∀ b z, D v (fun j ↦ b + z j) = D v z) :
    let Y₀ (v : ℝ) := wilsonExteriorHeatTransport (a v) (D v)
    Measurable ((Ioo 0 t ×ˢ (univ : Set (J → T))).indicator (uncurry Y₀)) →
    (∃ C : ℝ, 0 ≤ C ∧ ∀ v ∈ Ioo 0 t, ∀ z, ‖Y₀ v z‖ ≤ C) →
    (∀ z, F₁ z = wilsonExteriorHeatTransport (a 0) F₀ z + ∫ v in Ioo 0 t, Y₀ v z) →
    let f₀ := wilsonEndpointRelativeProfile e F₀
    let f₁ := wilsonEndpointRelativeProfile e F₁
    let d (v : ℝ) := wilsonEndpointRelativeProfile e (D v)
    let Y (v : ℝ) := wilsonExteriorHeatTransport (a v) (wilsonRelativeLift (d v))
    Measurable ((Ioo 0 t ×ˢ (univ : Set Z)).indicator (uncurry Y)) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ v ∈ Ioo 0 t, ∀ z, ‖Y v z‖ ≤ C) ∧
    (∀ z, wilsonRelativeLift f₁ z = wilsonExteriorHeatTransport (a 0) (wilsonRelativeLift f₀) z +
       ∫ v in Ioo 0 t, Y v z) := by
  intro Y₀ hYM hYB hEq f₀ f₁ d Y
  let R (z : Z) := z ∘ e.symm
  have hRM : Measurable R := measurable_pi_lambda _ fun j ↦ measurable_pi_apply (e.symm j)
  have hY (v : ℝ) (hv : v ∈ Ioo 0 t) (z : Z) : Y v z = Y₀ v (R z) := by
    change wilsonExteriorHeatTransport (a v) (wilsonRelativeLift (wilsonEndpointRelativeProfile e (D v))) z = _
    rw [wilsonEndpointRelativeProfile_lift_eq e (hD v hv)]
    exact wilsonExteriorHeatTransport_reindex e (a v) (D v) z
  refine ⟨?_, ?_, ?_⟩
  · let Q (q : ℝ × Z) := (Ioo 0 t ×ˢ univ).indicator (uncurry Y₀) (q.1, R q.2)
    have hComp : Measurable Q :=
      hYM.comp (measurable_fst.prodMk (hRM.comp measurable_snd))
    have hEq : Q = (Ioo 0 t ×ˢ (univ : Set Z)).indicator (uncurry Y) := by
      funext q
      dsimp only [Q]
      by_cases hq : q.1 ∈ Ioo 0 t
      · have hA : (q.1, R q.2) ∈ Ioo 0 t ×ˢ (univ : Set (J → T)) := ⟨hq, mem_univ _⟩
        have hB : q ∈ Ioo 0 t ×ˢ (univ : Set Z) := ⟨hq, mem_univ _⟩
        rw [indicator_of_mem hA, indicator_of_mem hB]
        exact (hY q.1 hq q.2).symm
      · have hA : (q.1, R q.2) ∉ Ioo 0 t ×ˢ (univ : Set (J → T)) := fun h ↦ hq h.1
        have hB : q ∉ Ioo 0 t ×ˢ (univ : Set Z) := fun h ↦ hq h.1
        rw [indicator_of_not_mem hA, indicator_of_not_mem hB]
    exact hEq ▸ hComp
  · obtain ⟨C, hC, hB⟩ := hYB
    exact ⟨C, hC, fun v hv z ↦ (congrArg norm (hY v hv z)).symm ▸ hB v hv (R z)⟩
  · intro z
    change wilsonRelativeLift (wilsonEndpointRelativeProfile e F₁) z =
      wilsonExteriorHeatTransport (a 0) (wilsonRelativeLift (wilsonEndpointRelativeProfile e F₀)) z + _
    rw [wilsonEndpointRelativeProfile_lift_eq e hF₁, wilsonEndpointRelativeProfile_lift_eq e hF₀,
      wilsonExteriorHeatTransport_reindex]
    change F₁ (R z) = wilsonExteriorHeatTransport (a 0) F₀ (R z) + ∫ v in Ioo 0 t, Y v z
    rw [hEq (R z)]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioo (fun v hv ↦ (hY v hv z).symm)

end PAM4D
