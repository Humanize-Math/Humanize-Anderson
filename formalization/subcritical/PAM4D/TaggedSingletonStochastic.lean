import PAM4D.TaggedSingletonPhysicalMass
import PAM4D.WilsonEndpointSourceNorm

/-!
# Actual coefficient masses of the two rooted binary sources
-/

open Function MeasureTheory Finset Polynomial
open scoped BigOperators Classical ContinuousMap Polynomial

noncomputable section

namespace PAM4D

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {L : ℝ} [Fact (0 < L)] {B : ℝ}
local notation "T" => PAMTorus L

set_option maxHeartbeats 900000 in
/-- The Wilson binary term at a prescribed degree split has the exact
stationary zero mode on the common white-noise sample. For two slots
this applies to both singleton orientations, each at the incident mass. -/
theorem wilsonBinaryEndpoint_actual_short_mass {V : Type} [Fintype V]
    (hL : 1 ≤ L) (W : WhiteNoiseLaw (volume : Measure T) P) {φ : Coordinates 4 → ℝ}
    (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
    (hφM : Measurable (torusRealMollifier L φ)) (hB : ∀ a, |torusRealMollifier L φ a| ≤ B)
    (ξ : T → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
    (hVersion : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hB a))
    (sample : Ω → C(T, ℂ)) (hSample : ∀ᵐ ω ∂P, ∀ a, sample ω a = (ξ a ω : ℂ))
    (m : V → ℂ) {δ r : ℝ} (hδ : δ < 1 / 2) (hr : 0 < r) (hTime : 0 < δ*r^2)
    {G Q : V → ℂ[X]} (hG : ∀ v, VanishesBelow 1 (G v)) (hQ : ∀ v, VanishesBelow 2 (Q v))
    (M n : V → ℕ) (i : V) (a b : ℕ) (A : Finset V) (hA : A ⊆ hierarchyRemaining i) :
    let X (i : V) (j : ℕ) (x y : T) (ω : Ω) :=
      wilsonSmoothedVertexEndpoint (u := 1) (by simp) (by simp) (m i) (G i) (Q i) (M i) j
        hTime (r^2) (sample ω) x y
    let A' := hierarchyRemaining i \ A
    let F := wilsonLeftEndpointFamily (P := P) X i n a A
    let D := wilsonRightEndpointFamily (P := P) X i n b A'
    (∫ z : V × Bool → T, ∫ p : T × T, taggedMixed22Head4 δ r (m i) (p.1-p.2) *
      (wilsonOneRootDensity (P := P) (fun j => X j (n j) (z (j,false)) (z (j,true)))
        (X i a (z (i,false)) p.1) A *
       wilsonOneRootDensity (P := P) (fun j => X j (n j) (z (j,false)) (z (j,true)))
        (X i b p.2 (z (i,true))) A') ∂(volume.prod volume)) =
      (L^4 : ℝ) • (((2*r^2 : ℝ) * Complex.exp (-(m i) * (r^2 : ℝ))) *
        ((∫ z : WilsonBlockExterior A → T, F (unoptionEndpoints (z,0))) *
          (∫ z : WilsonBlockExterior A' → T, D (unoptionEndpoints (z,0))))) := by
  intro X A' F D
  let dL (v : Option (WilsonBlockSlot A)) := v.elim i fun j => j.1
  let nL (v : Option (WilsonBlockSlot A)) := v.elim a fun j => n j.1
  let dR (v : Option (WilsonBlockSlot A')) := v.elim i fun j => j.1
  let nR (v : Option (WilsonBlockSlot A')) := v.elim b fun j => n j.1
  have hRegular := @wilsonEndpointFamily_actual_regular Ω _ P _ L _ B
  obtain ⟨_, hLC, hLS⟩ := hRegular (V := V) (I := Option (WilsonBlockSlot A)) none dL
    (wilsonLeftEndpointIndex A) hL W hφ hcφ hφM hB ξ hξ hVersion sample hSample
    (u := 1) (by simp) (by simp) m hTime (r^2) hG hQ M nL
  obtain ⟨_, hRC, hRS⟩ := hRegular (V := V) (I := Option (WilsonBlockSlot A')) none dR
    (wilsonRightEndpointIndex A') hL W hφ hcφ hφM hB ξ hξ hVersion sample hSample
    (u := 1) (by simp) (by simp) m hTime (r^2) hG hQ M nR
  have hFEq : F = fun z : Option (WilsonBlockExterior A) → T =>
      wilsonEndpointFamily (P := P) (fun v => X (dL v) (nL v)) (z ∘ wilsonLeftEndpointIndex A) := by
    funext z
    unfold F wilsonLeftEndpointFamily
    congr 1
    funext j
    cases j <;> rfl
  have hDEq : D = fun z : Option (WilsonBlockExterior A') → T =>
      wilsonEndpointFamily (P := P) (fun v => X (dR v) (nR v)) (z ∘ wilsonRightEndpointIndex A') := by
    funext z
    unfold D wilsonRightEndpointFamily
    congr 1
    funext j
    cases j <;> rfl
  have hF : Continuous F ∧ ∀ x z, F (fun j => x + z j) = F z := by
    rw [hFEq]
    exact ⟨hLC,hLS⟩
  have hD : Continuous D ∧ ∀ x z, D (fun j => x + z j) = D z := by
    rw [hDEq]
    exact ⟨hRC,hRS⟩
  let J := WilsonBlockExterior A ⊕ WilsonBlockExterior A'
  let e := wilsonBinaryExteriorIndex i A hA
  let E := MeasurableEquiv.piCongrLeft (fun _ : J => T) e.symm
  have hE := volume_measurePreserving_piCongrLeft (fun _ : J => T) e.symm
  have hComp (z : V × Bool → T) : E z = z ∘ e := by
    funext j
    have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : J => T) e.symm z (e j)
    simpa only [e.symm_apply_apply, Function.comp_apply] using h
  let H := taggedMixed22Head4 (L := L) δ r (m i)
  have hReindex : (∫ z : V × Bool → T, endpointBinarySource F D H (z ∘ e)) =
      ∫ z, endpointBinarySource F D H z := by
    have h := hE.integral_comp' (endpointBinarySource F D H)
    change (∫ z : V × Bool → T, endpointBinarySource F D H (E z)) = _ at h
    simpa only [hComp] using h
  have hTerms := wilsonBinaryEndpointSource_eq (P := P) X i n a b A hA H
  refine (integral_congr_ae (.of_forall fun z => (hTerms z).symm)).trans ?_
  change (∫ z : V × Bool → T, endpointBinarySource F D H (z ∘ e)) = _
  rw [hReindex]
  exact taggedEndpointBinarySource4_short_mass F D hF.1 hD.1 hF.2 hD.2 hδ hr (m i)

end PAM4D
