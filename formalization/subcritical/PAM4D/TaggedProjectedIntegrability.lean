import PAM4D.TaggedUpwardPhysicalMass

/-!
# Actual integrability before grouping the projected covariance source
-/

open Function MeasureTheory Set Finset Polynomial
open scoped BigOperators Classical ContinuousMap Polynomial

noncomputable section

namespace PAM4D

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {L : ℝ} [Fact (0 < L)] {B : ℝ}
local notation "T" => PAMTorus L

omit [Fact (0 < L)] in
theorem endpointUpwardIntegrand_continuous4 {I : Type*} [Fintype I] (F : (Option (Option I) → T) → ℂ)
    (H : T → ℂ) (hF : Continuous F) (hH : Continuous H) :
    Continuous (fun z : (I → T) × T × T => H (z.2.1-z.2.2) * F (insertUpwardEndpoints z.1 z.2.1 z.2.2)) := by
  have hA : Continuous (fun z : (I → T) × T × T => insertUpwardEndpoints z.1 z.2.1 z.2.2) := by
    unfold insertUpwardEndpoints
    exact continuous_unoptionEndpoints.comp
      ((continuous_unoptionEndpoints.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
        (continuous_snd.comp continuous_snd))
  exact (hH.comp ((continuous_fst.sub continuous_snd).comp continuous_snd)).mul (hF.comp hA)

theorem endpointUpwardSource_continuous4 {I : Type*} [Fintype I] (F : (Option (Option I) → T) → ℂ)
    (H : T → ℂ) (hF : Continuous F) (hH : Continuous H) : Continuous (endpointUpwardSource F H) := by
  simpa only [Measure.restrict_univ, endpointUpwardSource] using
    continuous_parametric_integral_of_continuous (μ := (volume : Measure T).prod (volume : Measure T))
      (endpointUpwardIntegrand_continuous4 F H hF hH) (isCompact_univ : IsCompact (Set.univ : Set (T × T)))

omit [Fact (0 < L)] in
theorem endpointBinaryIntegrand_continuous4 {I J : Type*} [Fintype I] [Fintype J]
    (F : (Option I → T) → ℂ) (G : (Option J → T) → ℂ) (H : T → ℂ)
    (hF : Continuous F) (hG : Continuous G) (hH : Continuous H) :
    Continuous (fun z : (I ⊕ J → T) × T × T =>
      F (unoptionEndpoints (z.1 ∘ Sum.inl, z.2.1)) * H (z.2.1-z.2.2) *
        G (unoptionEndpoints (z.1 ∘ Sum.inr, z.2.2))) := by
  have hA : Continuous (fun z : (I ⊕ J → T) × T × T => unoptionEndpoints (z.1 ∘ Sum.inl, z.2.1)) :=
    continuous_unoptionEndpoints.comp ((continuous_pi fun j => (continuous_apply (Sum.inl j)).comp
      continuous_fst).prodMk (continuous_fst.comp continuous_snd))
  have hB : Continuous (fun z : (I ⊕ J → T) × T × T => unoptionEndpoints (z.1 ∘ Sum.inr, z.2.2)) :=
    continuous_unoptionEndpoints.comp ((continuous_pi fun j => (continuous_apply (Sum.inr j)).comp
      continuous_fst).prodMk (continuous_snd.comp continuous_snd))
  exact ((hF.comp hA).mul (hH.comp ((continuous_fst.sub continuous_snd).comp continuous_snd))).mul (hG.comp hB)

theorem endpointBinarySource_continuous4 {I J : Type*} [Fintype I] [Fintype J]
    (F : (Option I → T) → ℂ) (G : (Option J → T) → ℂ) (H : T → ℂ)
    (hF : Continuous F) (hG : Continuous G) (hH : Continuous H) : Continuous (endpointBinarySource F G H) := by
  simpa only [Measure.restrict_univ, endpointBinarySource] using
    continuous_parametric_integral_of_continuous (μ := (volume : Measure T).prod (volume : Measure T))
      (endpointBinaryIntegrand_continuous4 F G H hF hG hH) (isCompact_univ : IsCompact (Set.univ : Set (T × T)))

private theorem integrable_endpointPortSlice4 {A : Type*} [TopologicalSpace A] (a : A)
    (F : A × (T × T) → ℂ) (hF : Continuous F) :
    Integrable (fun p : T × T => F (a,p)) ((volume : Measure T).prod (volume : Measure T)) :=
  (hF.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

set_option maxHeartbeats 1200000 in
/-- Every fixed degree summand of the actual Wilson short source is an
integrable function of the full exterior array. In particular grouping
the finite degree sums commutes with the genuine Haar integral. -/
theorem wilsonShortEndpointSources4_integrable {V : Type} [Fintype V]
    (hL : 1 ≤ L) (W : WhiteNoiseLaw (volume : Measure T) P) {φ : Coordinates 4 → ℝ}
    (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
    (hφM : Measurable (torusRealMollifier L φ)) (hB : ∀ a, |torusRealMollifier L φ a| ≤ B)
    (ξ : T → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
    (hVersion : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hB a))
    (sample : Ω → C(T, ℂ)) (hSample : ∀ᵐ ω ∂P, ∀ a, sample ω a = (ξ a ω : ℂ))
    (m : V → ℂ) {δ r : ℝ} (hδ : δ < 1 / 2) (hr : 0 < r) (hTime : 0 < δ*r^2)
    {G Q : V → ℂ[X]} (hG : ∀ v, VanishesBelow 1 (G v)) (hQ : ∀ v, VanishesBelow 2 (Q v))
    (M n : V → ℕ) (i : V) (a b : ℕ) :
    let X (i : V) (j : ℕ) (x y : T) (ω : Ω) :=
      wilsonSmoothedVertexEndpoint (u := 1) (by simp) (by simp) (m i) (G i) (Q i) (M i) j
        hTime (r^2) (sample ω) x y
    let H := taggedMixed22Head4 δ r (m i)
    (Integrable (endpointUpwardSource (wilsonUpwardEndpointFamily (P := P) X i n a b) H) ∧
      ∀ z : V × Bool → T, Integrable (fun p : T × T => H (p.1-p.2) *
        wilsonUpwardEndpointFamily (P := P) X i n a b (insertUpwardEndpoints z p.1 p.2)) (volume.prod volume)) ∧
      ∀ (A : Finset V) (hA : A ⊆ hierarchyRemaining i),
        let e := wilsonBinaryExteriorIndex i A hA
        let F := wilsonLeftEndpointFamily (P := P) X i n a A
        let D := wilsonRightEndpointFamily (P := P) X i n b (hierarchyRemaining i \ A)
        Integrable (fun z : V × Bool → T => endpointBinarySource F D H (z ∘ (⇑e))) ∧
          ∀ z : V × Bool → T, Integrable (fun p : T × T =>
            F (unoptionEndpoints (z ∘ e ∘ Sum.inl,p.1)) * H (p.1-p.2) *
              D (unoptionEndpoints (z ∘ e ∘ Sum.inr,p.2))) (volume.prod volume) := by
  intro X H
  have hθ : 0 < (1-2*δ)*r^2 := mul_pos (by linarith) (by positivity)
  have hH : Continuous H := continuous_const.mul (Complex.continuous_ofReal.comp
    (uvCompactTorusHeat4_continuous hθ))
  have hRegular := @wilsonEndpointFamily_actual_regular Ω _ P _ L _ B
  let dUp (v : Option (Option (WilsonOtherSlot i))) := v.elim i (fun q => q.elim i fun j => j.1)
  let nUp (v : Option (Option (WilsonOtherSlot i))) := v.elim a (fun q => q.elim b fun j => n j.1)
  obtain ⟨_,hUC,_⟩ := hRegular (V := V) (I := Option (Option (WilsonOtherSlot i))) none dUp
    (wilsonUpwardEndpointIndex i) hL W hφ hcφ hφM hB ξ hξ hVersion sample hSample
    (u := 1) (by simp) (by simp) m hTime (r^2) hG hQ M nUp
  let Fup := wilsonUpwardEndpointFamily (P := P) X i n a b
  have hUpEq : Fup = fun z : Option (Option (V × Bool)) → T =>
      wilsonEndpointFamily (P := P) (fun v => X (dUp v) (nUp v)) (z ∘ wilsonUpwardEndpointIndex i) := by
    funext z
    unfold Fup wilsonUpwardEndpointFamily
    congr 1
    funext j
    rcases j with (_ | _ | j) <;> rfl
  have hUp : Continuous Fup := hUpEq.symm ▸ hUC
  refine ⟨⟨(endpointUpwardSource_continuous4 Fup H hUp hH).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _), ?_⟩, ?_⟩
  · intro z
    exact integrable_endpointPortSlice4 z _ (endpointUpwardIntegrand_continuous4 Fup H hUp hH)
  intro A hA e F G₀
  let D := hierarchyRemaining i \ A
  let dL (v : Option (WilsonBlockSlot A)) := v.elim i fun j => j.1
  let nL (v : Option (WilsonBlockSlot A)) := v.elim a fun j => n j.1
  let dR (v : Option (WilsonBlockSlot D)) := v.elim i fun j => j.1
  let nR (v : Option (WilsonBlockSlot D)) := v.elim b fun j => n j.1
  obtain ⟨_,hLC,_⟩ := hRegular (V := V) (I := Option (WilsonBlockSlot A)) none dL
    (wilsonLeftEndpointIndex A) hL W hφ hcφ hφM hB ξ hξ hVersion sample hSample
    (u := 1) (by simp) (by simp) m hTime (r^2) hG hQ M nL
  obtain ⟨_,hRC,_⟩ := hRegular (V := V) (I := Option (WilsonBlockSlot D)) none dR
    (wilsonRightEndpointIndex D) hL W hφ hcφ hφM hB ξ hξ hVersion sample hSample
    (u := 1) (by simp) (by simp) m hTime (r^2) hG hQ M nR
  have hFEq : F = fun z : Option (WilsonBlockExterior A) → T =>
      wilsonEndpointFamily (P := P) (fun v => X (dL v) (nL v)) (z ∘ wilsonLeftEndpointIndex A) := by
    funext z
    unfold F wilsonLeftEndpointFamily
    congr 1
    funext j
    cases j <;> rfl
  have hGEq : G₀ = fun z : Option (WilsonBlockExterior D) → T =>
      wilsonEndpointFamily (P := P) (fun v => X (dR v) (nR v)) (z ∘ wilsonRightEndpointIndex D) := by
    funext z
    unfold G₀ wilsonRightEndpointFamily
    congr 1
    funext j
    cases j <;> rfl
  have hFC : Continuous F := hFEq.symm ▸ hLC
  have hGC : Continuous G₀ := hGEq.symm ▸ hRC
  have hReindex : Continuous (fun z : V × Bool → T => z ∘ e) :=
    continuous_pi fun j => continuous_apply (e j)
  refine ⟨((endpointBinarySource_continuous4 F G₀ H hFC hGC hH).comp hReindex).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _), ?_⟩
  intro z
  exact integrable_endpointPortSlice4 (z ∘ e) _ (endpointBinaryIntegrand_continuous4 F G₀ H hFC hGC hH)

end PAM4D
