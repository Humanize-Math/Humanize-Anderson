import FixedMass.PhysicalBinaryMassIdentity
import FixedMass.PhysicalArityProfile

/-! The physical binary term expressed using full cumulant masses,
with daughter counts independent of the endpoint names. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def physicalArityFullMass {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {t : ℝ} (ht : 0 < t) (V : Ω → UnitTorusOperator) (k : ℕ) : ℂ :=
  ∫ z,physicalHeatCumulant P ht (fun _ : Fin k ↦ V) z

theorem integral_physicalHeatCumulant_eq_arityFullMass {Ω I : Type*}
    [MeasurableSpace Ω] [Fintype I] (P : Measure Ω)
    {t : ℝ} (ht : 0 < t) (V : Ω → UnitTorusOperator) (k : ℕ) (hCard : Fintype.card I = k) :
    (∫ z,physicalHeatCumulant P ht (fun _ : I ↦ V) z) = physicalArityFullMass P ht V k := by
  let e : I ≃ Fin k := (Fintype.equivFin I).trans (finCongr hCard)
  let E := Equiv.prodCongr e (Equiv.refl Bool)
  let T := MeasurableEquiv.piCongrLeft (fun _ : I × Bool ↦ UnitTorus) E.symm
  have hT := volume_measurePreserving_piCongrLeft (fun _ : I × Bool ↦ UnitTorus) E.symm
  have hEq (z : Fin k × Bool → UnitTorus) : T z = z ∘ E := by
    funext j
    have hh := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : I × Bool ↦ UnitTorus) E.symm z (E j)
    simpa only [E.symm_apply_apply,Function.comp_apply] using hh
  have h := (hT.integral_comp' (physicalHeatCumulant P ht (fun _ : I ↦ V))).symm
  change _ = ∫ z,physicalHeatCumulant P ht (fun _ : I ↦ V) (T z) at h
  refine h.trans (integral_congr_ae (.of_forall fun z ↦ ?_))
  change physicalHeatCumulant P ht (fun _ : I ↦ V) (T z) =
    physicalHeatCumulant P ht (fun _ : Fin k ↦ V) z
  rw [hEq,physicalHeatCumulant_slot_reindex P ht V e]

theorem integral_physicalBinaryDaughter_eq_arityFullMass {Ω J : Type*}
    [MeasurableSpace Ω] [Fintype J] (P : Measure Ω)
    {t : ℝ} (ht : 0 < t) (V : Ω → UnitTorusOperator) (outer : Bool) :
    (∫ z,physicalBinaryDaughter (J := J) P ht V outer z) =
      physicalArityFullMass P ht V (Fintype.card J+1) := by
  let e := binaryDaughterEndpointEquiv (J := J) outer
  let E := MeasurableEquiv.piCongrLeft (fun _ : Option J × Bool ↦ UnitTorus) e.symm
  have hE := volume_measurePreserving_piCongrLeft (fun _ : Option J × Bool ↦ UnitTorus) e.symm
  have hEq (z : Option (Option (J × Bool)) → UnitTorus) : E z = z ∘ e := by
    funext j
    have hh := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Option J × Bool ↦ UnitTorus)
      e.symm z (e j)
    simpa only [e.symm_apply_apply,Function.comp_apply] using hh
  have h := hE.integral_comp' (physicalHeatCumulant P ht (fun _ : Option J ↦ V))
  change (∫ z : Option (Option (J × Bool)) → UnitTorus,
    physicalHeatCumulant P ht (fun _ : Option J ↦ V) (E z)) = _ at h
  simp_rw [hEq] at h
  exact h.trans (integral_physicalHeatCumulant_eq_arityFullMass P ht V _
    (by simp only [Fintype.card_option]))

set_option maxHeartbeats 1300000 in
theorem physicalGeneratorBinary_mass_eq {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (P : Measure Ω) [IsFiniteMeasure P] {m α r M : ℝ} (hα : 0 < α) (hα' : α < 1 / 2)
    (hr : 0 < r) (hM : 0 ≤ M) (V : Ω → UnitTorusOperator)
    (hV : ∀ f, Measurable (fun ω ↦ V ω f)) (hB : ∀ ω, ‖V ω‖ ≤ M)
    (i : I) {S : Finset I} (hS : S ⊆ hierarchyRemaining i) :
    let ht := mul_pos hα (sq_pos_of_pos hr)
    let T := hierarchyRemaining i \ S
    let Fl := physicalBinaryDaughter (J := {j : I // j ∈ S}) P ht V false
    let Fr := physicalBinaryDaughter (J := {j : I // j ∈ T}) P ht V true
    (∀ a x, physicalHeatCumulant P ht (fun _ : Option {j : I // j ∈ S} ↦ V) ((a+·) ∘ x) =
      physicalHeatCumulant P ht (fun _ : Option {j : I // j ∈ S} ↦ V) x) →
    (∀ a x, physicalHeatCumulant P ht (fun _ : Option {j : I // j ∈ T} ↦ V) ((a+·) ∘ x) =
      physicalHeatCumulant P ht (fun _ : Option {j : I // j ∈ T} ↦ V) x) →
    (∫ x, endpointBinarySource Fl Fr (physicalResidualConnector m α (r^2))
      (x ∘ binaryExteriorEquiv i hS)) =
      ((2*r^2*Real.exp (-(m*r^2)) : ℝ) : ℂ) *
        (physicalArityFullMass P ht V (S.card+1)*physicalArityFullMass P ht V (T.card+1)) := by
  intro ht T Fl Fr hSl hSr
  let el := binaryDaughterEndpointEquiv (J := {j : I // j ∈ S}) false
  let er := binaryDaughterEndpointEquiv (J := {j : I // j ∈ T}) true
  have hFl : Continuous Fl := (continuous_physicalHeatCumulant_of_operator_bound P ht hM
    (fun _ : Option {j : I // j ∈ S} ↦ V) (fun _ ↦ hV) (fun _ ↦ hB)).comp
      (continuous_pi fun j ↦ continuous_apply (el j))
  have hFr : Continuous Fr := (continuous_physicalHeatCumulant_of_operator_bound P ht hM
    (fun _ : Option {j : I // j ∈ T} ↦ V) (fun _ ↦ hV) (fun _ ↦ hB)).comp
      (continuous_pi fun j ↦ continuous_apply (er j))
  let E := binaryExteriorEquiv i hS
  let e := MeasurableEquiv.piCongrLeft (fun _ : Option ({j : I // j ∈ S} × Bool) ⊕
      Option ({j : I // j ∈ T} × Bool) ↦ UnitTorus) E.symm
  have he := volume_measurePreserving_piCongrLeft
    (fun _ : Option ({j : I // j ∈ S} × Bool) ⊕ Option ({j : I // j ∈ T} × Bool) ↦ UnitTorus) E.symm
  let F := endpointBinarySource Fl Fr (physicalResidualConnector m α (r^2))
  have hEq (z : I × Bool → UnitTorus) : e z = z ∘ E := by
    funext j
    have hh := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ ↦ UnitTorus) E.symm z (E j)
    simpa only [E.symm_apply_apply,Function.comp_apply] using hh
  have hh := he.integral_comp' F
  change (∫ z : I × Bool → UnitTorus,F (e z)) = _ at hh
  simp_rw [hEq] at hh
  change (∫ z : I × Bool → UnitTorus,F (z ∘ E)) = _
  rw [hh]
  unfold F
  rw [physicalStationaryBinarySource_mass_eq Fl Fr hFl hFr
    (fun a z ↦ hSl a (z ∘ el)) (fun a z ↦ hSr a (z ∘ er)) hα' hr]
  congr 2
  · have hh := integral_physicalBinaryDaughter_eq_arityFullMass (J := {j : I // j ∈ S}) P ht V false
    simpa only [Fintype.card_coe] using hh
  · have hh := integral_physicalBinaryDaughter_eq_arityFullMass (J := {j : I // j ∈ T}) P ht V true
    simpa only [Fintype.card_coe T] using hh

end FixedMass

