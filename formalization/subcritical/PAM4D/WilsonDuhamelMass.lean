import PAM4D.WilsonDuhamelReindex
import PAM4D.WilsonTransportedSourceBound

/-!
# Exact relative mass evolution of the physical Duhamel path
-/

open Function MeasureTheory Polynomial Set
open scoped BigOperators Classical ContinuousMap Polynomial Topology ENNReal

noncomputable section
namespace PAM4D

variable {L : ℝ} [Fact (0 < L)] {n : ℕ}
local notation "T" => PAMTorus L
local notation "R" => (Fin n → T)
local notation "Z" => (Fin (n + 1) → T)

set_option maxHeartbeats 650000 in
theorem wilsonEndpointRelativeMass_norm_le {I : Type*} [Fintype I] (e : Fin (n + 1) ≃ I)
    {r : ℝ} (hr : 0 < r) (p : ℕ) {F : (I → T) → ℂ} (hF : Continuous F)
    (hS : ∀ a z, F (fun j ↦ a + z j) = F z) :
    ‖∫ z : R, wilsonEndpointRelativeProfile e F z‖ₑ ≤ endpointAnchoredNorm r p F := by
  let f := wilsonEndpointRelativeProfile e F
  have hf : Continuous f := wilsonEndpointRelativeProfile_continuous e hF
  let w := uvScaledExteriorWeight (n := n) (L := L) r p
  have hw : Continuous w := uvScaledExteriorWeight_continuous r p L
  have hI : Integrable f := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hWI : Integrable (fun z ↦ w z * ‖f z‖) :=
    (hw.mul hf.norm).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hM := uvMass_norm_le_weighted (volume : Measure R) (uvScaledExteriorWeight_one_le hr p) hI hWI
  have hEq : endpointAnchoredNorm r p (wilsonRelativeLift f) = endpointAnchoredNorm r p F := by
    rw [wilsonEndpointRelativeProfile_lift_eq e hS]
    exact endpointAnchoredNorm_reindex 0 e r p F hF.measurable hS
  rw [← hEq, endpointAnchoredNorm_relativeLift hr p hf.measurable hf, ← ofReal_norm_eq_enorm]
  exact ENNReal.ofReal_le_ofReal hM

set_option maxHeartbeats 850000 in
theorem wilsonRelativeDuhamel_mass (t : ℝ) (a : ℝ → ℝ) (ha₀ : 0 < a 0) (ha : ∀ v ∈ Ioo 0 t, 0 < a v)
    (f₀ f₁ : R → ℂ) (d : ℝ → R → ℂ) (hf₀ : Continuous f₀) (hd : ∀ v ∈ Ioo 0 t, Continuous (d v)) :
    let Y (v : ℝ) := wilsonExteriorHeatTransport (a v) (wilsonRelativeLift (d v))
    Measurable ((Ioo 0 t ×ˢ (univ : Set Z)).indicator (uncurry Y)) →
    (∃ C : ℝ, 0 ≤ C ∧ ∀ v ∈ Ioo 0 t, ∀ z, ‖Y v z‖ ≤ C) →
    (∀ z, wilsonRelativeLift f₁ z = wilsonExteriorHeatTransport (a 0) (wilsonRelativeLift f₀) z +
       ∫ v in Ioo 0 t, Y v z) →
    (∫ z, f₁ z) = (∫ z, f₀ z) + ∫ v in Ioo 0 t, ∫ z, d v z := by
  intro Y hYM hYB hEq
  let ν := (volume : Measure ℝ).restrict (Ioo 0 t)
  haveI : IsFiniteMeasure ν := ⟨by simp [ν, Measure.restrict_apply, Real.volume_Ioo]⟩
  let U : Set (ℝ × Z) := Ioo 0 t ×ˢ univ
  let Ycut (q : ℝ × R) := U.indicator (uncurry Y) (q.1, Fin.cons 0 q.2)
  have hAnchorM : Measurable (Fin.cons (α := fun _ : Fin (n + 1) ↦ T) 0) := by
    apply measurable_pi_lambda
    intro j
    refine Fin.cases ?_ (fun j ↦ ?_) j
    · simpa only [Fin.cons_zero] using measurable_const
    · simpa only [Fin.cons_succ] using measurable_pi_apply j
  have hYcutM : Measurable Ycut := hYM.comp (measurable_fst.prodMk (hAnchorM.comp measurable_snd))
  obtain ⟨C,hC,hB⟩ := hYB
  have hYcut_eq {v : ℝ} (hv : v ∈ Ioo 0 t) (z : R) : Ycut (v,z) = Y v (Fin.cons 0 z) :=
    indicator_of_mem (show (v, Fin.cons 0 z) ∈ U from ⟨hv, mem_univ _⟩) _
  have hCY (q : ℝ × R) : ‖Ycut q‖ ≤ C := by
    by_cases hq : q.1 ∈ Ioo 0 t
    · rw [show Ycut q = Y q.1 (Fin.cons 0 q.2) from hYcut_eq hq q.2]
      exact hB q.1 hq _
    · dsimp [Ycut]
      rw [indicator_of_not_mem (show (q.1, Fin.cons 0 q.2) ∉ U from fun h ↦ hq h.1), norm_zero]
      exact hC
  have hYI : Integrable Ycut (ν.prod volume) :=
    (integrable_const C).mono' hYcutM.aestronglyMeasurable (.of_forall hCY)
  have hMass (a : ℝ) (ha : 0 < a) {f : R → ℂ} (hf : Continuous f) :
      let g (z : R) := wilsonExteriorHeatTransport a (wilsonRelativeLift f) (Fin.cons 0 z)
      (∫ z, g z) = ∫ z, f z := by
    intro g
    let F : C(R,ℂ) := ⟨f,hf⟩
    have h := wilsonExteriorHeatTransport_relativeLift ha hf.measurable F.norm_coe_le_norm
    change (∫ z : R, wilsonExteriorHeatTransport a (wilsonRelativeLift f) (Fin.cons 0 z)) = _
    simp only [h, wilsonRelativeLift_cons_zero]
    exact compactRelativeSmoothing4_integral L ha f hf.measurable F.norm_coe_le_norm
  let F₀ (z : R) := wilsonExteriorHeatTransport (a 0) (wilsonRelativeLift f₀) (Fin.cons 0 z)
  have hF₀C : Continuous F₀ :=
    (wilsonExteriorHeatTransport_continuous ha₀ (wilsonRelativeLift_continuous hf₀)).comp
      (wilsonRelativeAnchor_continuous (L := L) (n := n))
  have hF₀I : Integrable F₀ := hF₀C.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hD (z : R) : f₁ z = F₀ z + ∫ v, Ycut (v,z) ∂ν := by
    calc
      f₁ z = wilsonRelativeLift f₁ (Fin.cons 0 z) := (wilsonRelativeLift_cons_zero f₁ z).symm
      _ = F₀ z + ∫ v in Ioo 0 t, Y v (Fin.cons 0 z) := hEq (Fin.cons 0 z)
      _ = _ := congrArg (F₀ z + ·) (setIntegral_congr_fun measurableSet_Ioo (fun v hv ↦ (hYcut_eq hv z).symm))
  rw [funext hD, integral_add hF₀I hYI.integral_prod_right, ← integral_integral_swap hYI, hMass _ ha₀ hf₀]
  apply congrArg ((∫ z, f₀ z) + ·)
  apply setIntegral_congr_fun measurableSet_Ioo
  intro v hv
  have h := integral_congr_ae (μ := (volume : Measure R)) (.of_forall (hYcut_eq hv))
  exact h.trans (hMass (a v) (ha v hv) (hd v hv))

variable {Ω : Type*} {V : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [Fintype V]
local notation "WZ" => (V × Bool → PAMTorus L)

set_option maxHeartbeats 850000 in
theorem wilsonLogEndpointDensity_relativeMass_duhamel (hL : 1 ≤ L) (e : Fin (n + 1) ≃ V × Bool)
    (W : WhiteNoiseLaw (volume : Measure T) P) {φ : Coordinates 4 → ℝ}
    (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
    {B : ℝ} (hφM : Measurable (torusRealMollifier L φ)) (hB : ∀ a, |torusRealMollifier L φ a| ≤ B)
    (ξ : T → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
    (hVersion : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hB a))
    (A : Ω → C(T, ℂ)) (hA : ∀ᵐ ω ∂P, ∀ a, A ω a = (ξ a ω : ℂ))
    (hAM : StronglyMeasurable A) (hMom : ∀ d : ℕ, Integrable (fun ω ↦ (1 + ‖A ω‖) ^ d) P)
    {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : V → ℂ)
    {G Q : V → ℂ[X]} (hG : ∀ i, VanishesBelow 1 (G i)) (hQ : ∀ i, VanishesBelow 2 (Q i))
    (M d : V → ℕ) (hd : ∀ i, d i ≤ M i) {ε ρ γ δ t : ℝ}
    (hε : 0 < ε) (hρ : 0 < ρ) (hγ : 0 < γ) (hδ : 0 < δ) (hερ : ε ≤ ρ)
    (ht₀ : 0 < t) (ht : t < wilsonFullEnd ε ρ γ) (root : V) :
    let F := wilsonLogEndpointDensity (P := P) hu huRe m G Q M d (ρ := ρ) (γ := γ) hε hδ A
    let D := wilsonLogEndpointSource (P := P) hu huRe m G Q M d (ρ := ρ) (γ := γ) hε hδ A
    let b (v : ℝ) := ∫ z : R, wilsonEndpointRelativeProfile e (F v) z
    let f (v : ℝ) := ∫ z : R, wilsonEndpointRelativeProfile e (D v) z
    b t = b 0 + ∫ v in Ioo 0 t, f v := by
  intro F D b f
  let r := wilsonLogRadius ε
  let a (v : ℝ) := δ * (r t ^ 2 - r v ^ 2)
  have hr (v : ℝ) : 0 < r v := wilsonLogRadius_pos hε v
  have ha (v : ℝ) (hv : v < t) : 0 < a v := mul_pos hδ (sub_pos.mpr
    (pow_lt_pow_left₀ (wilsonLogRadius_strictMono hε hv) (hr v).le (by decide : 2 ≠ 0)))
  have hF (v : ℝ) : Continuous (F v) ∧ (∀ b z, F v (fun j ↦ b + z j) = F v z) ∧
      (∀ z, F v (-z) = F v z) :=
    wilsonLogEndpointDensity_continuous_stationary_even hL W hφ hcφ hφM hB ξ hξ hVersion A hA
      hu huRe m hG hQ M d (ρ := ρ) (γ := γ) hε hδ root v
  have hD (v : ℝ) (hv : v < t) : Continuous (D v) ∧ (∀ b z, D v (fun j ↦ b + z j) = D v z) ∧
      (∀ z, D v (-z) = D v z) :=
    wilsonLogEndpointSource_continuous_stationary_even hL W hφ hcφ hφM hB ξ hξ hVersion A hA
      hAM hMom hu huRe m hG hQ M d hd hε hγ hδ (hv.trans ht) root
  let Y₀ (v : ℝ) := wilsonExteriorHeatTransport (a v) (D v)
  have hYM₀ : Measurable ((Ioo 0 t ×ˢ (univ : Set WZ)).indicator (uncurry Y₀)) :=
    wilsonLogEndpointTransportedSource_measurable hL W hφ hcφ hφM hB ξ hξ hVersion A hA hAM hMom
      hu huRe m hG hQ M d hd hε hγ hδ ht root
  have hYB₀ : ∃ K : ℝ, 0 ≤ K ∧ ∀ v ∈ Ioo 0 t, ∀ z, ‖Y₀ v z‖ ≤ K :=
    wilsonLogEndpointTransportedSource_bounded hL W hφ hcφ hφM hB ξ hξ hVersion A hA hAM hMom
      hu huRe m hG hQ M d hd hε hρ hγ hδ ht root
  have hEq₀ (z : WZ) : F t z = wilsonExteriorHeatTransport (a 0) (F 0) z + ∫ v in Ioo 0 t, Y₀ v z :=
    wilsonLogEndpointDensity_duhamel hL W hφ hcφ hφM hB ξ hξ hVersion A hA hAM hMom hu huRe
      m hG hQ M d hd hε hρ hγ hδ hερ ht₀ ht root z
  obtain ⟨hYM, hYB, hEq⟩ := wilsonRelativeDuhamel_reindex e t a (F 0) (F t) D (hF 0).2.1 (hF t).2.1
    (fun v hv ↦ (hD v hv.2).2.1) hYM₀ hYB₀ hEq₀
  exact wilsonRelativeDuhamel_mass t a (ha 0 ht₀) (fun v hv ↦ ha v hv.2)
    (wilsonEndpointRelativeProfile e (F 0)) (wilsonEndpointRelativeProfile e (F t))
    (fun v ↦ wilsonEndpointRelativeProfile e (D v)) (wilsonEndpointRelativeProfile_continuous e (hF 0).1)
    (fun v hv ↦ wilsonEndpointRelativeProfile_continuous e (hD v hv.2).1) hYM hYB hEq

end PAM4D
