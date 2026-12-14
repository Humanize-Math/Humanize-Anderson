import PAM4D.TaggedSingletonStochastic

/-!
# Exact projection of the full stochastic upward source
-/

open Function MeasureTheory Set Finset Polynomial
open scoped BigOperators Classical ContinuousMap Polynomial

noncomputable section

namespace PAM4D

variable {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L

def taggedUnoptionEquiv4 {I : Type*} : ((I → T) × T) ≃ᵐ (Option I → T) where
  toFun := unoptionEndpoints
  invFun := fun f => (fun j => f (some j), f none)
  left_inv := fun _ => rfl
  right_inv := fun _ => funext fun j => by cases j <;> rfl
  measurable_toFun := measurable_unoptionEndpoints
  measurable_invFun := (measurable_pi_lambda _ fun j : I => measurable_pi_apply (some j)).prodMk
    (measurable_pi_apply none)

theorem taggedUnoptionMeasurePreserving4 {I : Type*} [Fintype I] :
    MeasurePreserving (taggedUnoptionEquiv4 (L := L) (I := I)) ((volume : Measure (I → T)).prod volume) volume := by
  let e := taggedUnoptionEquiv4 (L := L) (I := I)
  refine ⟨e.measurable, ?_⟩
  refine (Measure.pi_eq (fun s _ => ?_)).symm
  have hPre : e ⁻¹' Set.pi univ s = (Set.pi univ (fun j => s (some j))) ×ˢ s none := by
    ext p
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod]
    refine ⟨fun h => ⟨fun j => h (some j), h none⟩, ?_⟩
    rintro ⟨hs,hn⟩ (_ | j)
    · exact hn
    · exact hs j
  rw [e.measurableEmbedding.map_apply, hPre, Measure.prod_prod]
  change (Measure.pi (fun _ : I => (volume : Measure T))) (Set.pi univ (fun j => s (some j))) *
    volume (s none) = ∏ j, volume (s j)
  rw [Measure.pi_pi, Fintype.prod_option, mul_comm]

/-- Full exterior integration of the actual upward contraction is the
single Haar integral of its contracted higher density, with both
internal endpoints inserted in the declared order. -/
theorem taggedEndpointUpwardSource4_integral {I : Type*} [Fintype I]
    (F : (Option (Option I) → T) → ℂ) (H : T → ℂ) (hF : Continuous F) (hH : Continuous H) :
    (∫ z, endpointUpwardSource F H z) = ∫ z : Option (Option I) → T,
      H (z (some none) - z none) * F z := by
  let A := I → T
  let B := T × T
  let C := Option (Option I) → T
  let μ : Measure A := volume
  let ν : Measure B := (volume : Measure T).prod volume
  let e : A × B ≃ᵐ C := ((MeasurableEquiv.prodAssoc : (A × T) × T ≃ᵐ A × (T × T)).symm.trans
    ((taggedUnoptionEquiv4 (L := L) (I := I)).prodCongr (MeasurableEquiv.refl T))).trans
      (taggedUnoptionEquiv4 (L := L) (I := Option I))
  have he : MeasurePreserving e (μ.prod ν) volume := by
    have h₀ : MeasurePreserving (MeasurableEquiv.prodAssoc : (A × T) × T ≃ᵐ A × (T × T))
        ((μ.prod volume).prod volume) (μ.prod ν) := measurePreserving_prodAssoc μ volume volume
    exact (taggedUnoptionMeasurePreserving4 (I := Option I)).comp
      (((taggedUnoptionMeasurePreserving4 (I := I)).prod (MeasurePreserving.id volume)).comp
        (MeasurePreserving.symm _ h₀))
  let J (z : C) := H (z (some none) - z none) * F z
  let G (z : A × B) := H (z.2.1-z.2.2) * F (insertUpwardEndpoints z.1 z.2.1 z.2.2)
  have hB : Continuous (fun z : A × B => insertUpwardEndpoints z.1 z.2.1 z.2.2) := by
    unfold insertUpwardEndpoints
    exact continuous_unoptionEndpoints.comp
      ((continuous_unoptionEndpoints.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
        (continuous_snd.comp continuous_snd))
  have hC : Continuous G := (hH.comp ((continuous_fst.comp continuous_snd).sub
    (continuous_snd.comp continuous_snd))).mul (hF.comp hB)
  letI : OpensMeasurableSpace A := inferInstanceAs (OpensMeasurableSpace (I → T))
  letI : OpensMeasurableSpace B := inferInstanceAs (OpensMeasurableSpace (T × T))
  letI : SecondCountableTopology A := inferInstanceAs (SecondCountableTopology (I → T))
  letI : SecondCountableTopology B := inferInstanceAs (SecondCountableTopology (T × T))
  have hI : Integrable G (μ.prod ν) := hC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫ a : A, ∫ b : B, G (a,b) ∂ν ∂μ) = ∫ z : C, J z
  exact (integral_prod G hI).symm.trans (he.integral_comp' J)

/-- Exact third-profile order in the covariance derivative. The first
coordinate is the left daughter's exterior endpoint. Relative
coordinates zero and one are the two interior endpoints. -/
def taggedUpwardEndpointOrder4 (i : Fin 2) : Fin 6 ≃ Option (Option (Fin 2 × Bool)) where
  toFun j := ![some (some (i,false)),some none,none,some (some (i,true)),
    some (some (i+1,false)),some (some (i+1,true))] j
  invFun
    | none => 2
    | some none => 1
    | some (some (j,b)) => if j = i then if b then 3 else 0 else if b then 5 else 4
  left_inv := by
    intro j
    fin_cases i <;> fin_cases j <;> rfl
  right_inv := by
    rintro (_ | _ | ⟨j,b⟩)
    · rfl
    · rfl
    · fin_cases i <;> fin_cases j <;> cases b <;> rfl

/-- Divide the integrated full upward term by the single Haar volume to
obtain the physical anchored third-profile test. The internal endpoint
separation is `z 0 - z 1` in each actual covariance split order. -/
theorem taggedEndpointUpwardSource4_anchored (i : Fin 2)
    (F : (Option (Option (Fin 2 × Bool)) → T) → ℂ) (H : T → ℂ)
    (hF : Continuous F) (hH : Continuous H) (hFS : ∀ a z, F (fun j => a + z j) = F z) :
    (∫ z, endpointUpwardSource F H z) = (L^4 : ℝ) • ∫ z : Fin 5 → T, H (z 0-z 1) *
      F (Fin.cons 0 z ∘ (taggedUpwardEndpointOrder4 i).symm) := by
  rw [taggedEndpointUpwardSource4_integral F H hF hH]
  let J (z : Option (Option (Fin 2 × Bool)) → T) := H (z (some none)-z none) * F z
  let e := taggedUpwardEndpointOrder4 i
  let E := MeasurableEquiv.piCongrLeft (fun _ : Option (Option (Fin 2 × Bool)) => T) e
  have hE := volume_measurePreserving_piCongrLeft (fun _ : Option (Option (Fin 2 × Bool)) => T) e
  have hComp (z : Fin 6 → T) : E z = z ∘ e.symm := by
    funext j
    have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Option (Option (Fin 2 × Bool)) => T)
      e z (e.symm j)
    simpa only [e.apply_symm_apply, Function.comp_apply] using h
  change (∫ z, J z) = _
  have hReindex : (∫ z : Fin 6 → T, J (z ∘ e.symm)) = ∫ z, J z := by
    have h := hE.integral_comp' J
    change (∫ z : Fin 6 → T, J (E z)) = _ at h
    simpa only [hComp] using h
  rw [← hReindex]
  have hR : Continuous (fun z : Fin 6 → T => z ∘ e.symm) :=
    continuous_pi fun j => continuous_apply (e.symm j)
  have hCont : Continuous (fun z : Fin 6 → T => J (z ∘ e.symm)) :=
    (hH.comp ((continuous_apply (e.symm (some none))).sub (continuous_apply (e.symm none)))).mul
      (hF.comp hR)
  have hSta (a : T) (z : Fin 6 → T) : J ((fun j => a + z j) ∘ e.symm) = J (z ∘ e.symm) := by
    simp only [J, Function.comp_apply, add_sub_add_left_eq_sub]
    exact congrArg (H _ * ·) (hFS a (z ∘ e.symm))
  rw [stationaryKernel_anchored_mass L (fun z : Fin 6 → T => J (z ∘ e.symm))
    (hCont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hSta]
  rfl

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ}

set_option maxHeartbeats 600000 in
/-- The upward source for the actual two-tag covariance on the common
white-noise sample projects to its anchored physical third cumulant. -/
theorem wilsonUpwardEndpoint_actual_short_mass
    (hL : 1 ≤ L) (W : WhiteNoiseLaw (volume : Measure T) P) {φ : Coordinates 4 → ℝ}
    (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
    (hφM : Measurable (torusRealMollifier L φ)) (hB : ∀ a, |torusRealMollifier L φ a| ≤ B)
    (ξ : T → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
    (hVersion : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hB a))
    (sample : Ω → C(T, ℂ)) (hSample : ∀ᵐ ω ∂P, ∀ a, sample ω a = (ξ a ω : ℂ))
    (m : Fin 2 → ℂ) {δ r : ℝ} (hδ : δ < 1 / 2) (hr : 0 < r) (hTime : 0 < δ*r^2)
    {G Q : Fin 2 → ℂ[X]} (hG : ∀ v, VanishesBelow 1 (G v)) (hQ : ∀ v, VanishesBelow 2 (Q v))
    (M n : Fin 2 → ℕ) (i : Fin 2) (a b : ℕ) :
    let X (i : Fin 2) (j : ℕ) (x y : T) (ω : Ω) :=
      wilsonSmoothedVertexEndpoint (u := 1) (by simp) (by simp) (m i) (G i) (Q i) (M i) j
        hTime (r^2) (sample ω) x y
    (∫ z : Fin 2 × Bool → T, ∫ p : T × T, taggedMixed22Head4 δ r (m i) (p.1-p.2) *
      wilsonTwoRootDensity (P := P) (fun j => X j (n j) (z (j,false)) (z (j,true)))
        (X i a (z (i,false)) p.1) (X i b p.2 (z (i,true))) (hierarchyRemaining i)
          ∂(volume.prod volume)) =
      (L^4 : ℝ) • taggedThirdDefectUpwardMass4 δ r (m i) 0 1
        (fun z : Fin 5 → T => wilsonUpwardEndpointFamily (P := P) X i n a b
          (Fin.cons 0 z ∘ (taggedUpwardEndpointOrder4 i).symm)) := by
  intro X
  let F := wilsonUpwardEndpointFamily (P := P) X i n a b
  let d (v : Option (Option (WilsonOtherSlot i))) := v.elim i (fun q => q.elim i fun j => j.1)
  let k (v : Option (Option (WilsonOtherSlot i))) := v.elim a (fun q => q.elim b fun j => n j.1)
  let H := taggedMixed22Head4 (L := L) δ r (m i)
  obtain ⟨_,hC,hS⟩ := wilsonEndpointFamily_actual_regular (P := P) (L := L) (V := Fin 2)
    (I := Option (Option (WilsonOtherSlot i))) none d (wilsonUpwardEndpointIndex i)
    hL W hφ hcφ hφM hB ξ hξ hVersion sample hSample (u := 1) (by simp) (by simp)
    m hTime (r^2) hG hQ M k
  have hFEq : F = fun z : Option (Option (Fin 2 × Bool)) → T =>
      wilsonEndpointFamily (P := P) (fun v => X (d v) (k v)) (z ∘ wilsonUpwardEndpointIndex i) := by
    funext z
    unfold F wilsonUpwardEndpointFamily
    congr 1
    funext j
    rcases j with (_ | _ | j) <;> rfl
  have hF : Continuous F ∧ ∀ x z, F (fun j => x + z j) = F z := by
    rw [hFEq]
    exact ⟨hC,hS⟩
  have hθ : 0 < (1-2*δ)*r^2 := mul_pos (by linarith) (by positivity)
  have hH : Continuous H := continuous_const.mul (Complex.continuous_ofReal.comp
    (uvCompactTorusHeat4_continuous hθ))
  have hTerms := wilsonUpwardEndpointSource_eq (P := P) X i n a b H
  refine (integral_congr_ae (.of_forall fun z => (hTerms z).symm)).trans ?_
  exact taggedEndpointUpwardSource4_anchored i F H hF.1 hH hF.2

end PAM4D
