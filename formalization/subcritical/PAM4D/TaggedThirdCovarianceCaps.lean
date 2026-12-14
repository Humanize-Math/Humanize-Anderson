import PAM4D.TaggedThirdBinaryCorrection
import PAM4D.WilsonLogProjectedCap

/-!
# Actual covariance caps on arbitrary binary daughter labelings
-/

open Function MeasureTheory Finset Polynomial
open scoped BigOperators Classical ContinuousMap Polynomial ENNReal

noncomputable section
namespace PAM4D

variable {Ω V : Type} [MeasurableSpace Ω] {P : Measure Ω} {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L

theorem taggedWilsonProjectedCovariance_order_independent {I : Type} [Fintype I] (e e' : Fin 4 ≃ I)
    (r : ℝ) (p : ℕ) {τ : ℝ} (hτ : 0 < τ) (F : (I → T) → ℂ)
    (hF : Continuous F) (hS : ∀ a z, F (fun j => a+z j) = F z) :
    wilsonProjectedEndpointNorm e r p τ F = wilsonProjectedEndpointNorm e' r p τ F := by
  rw [← taggedWilsonCovarianceDiagonal4_sub_projected e hτ p F hF hS,
    ← taggedWilsonCovarianceDiagonal4_sub_projected e' hτ p F hF hS]
  rw [wilsonEndpointRelativeMass_order_independent e e' F hF hS, taggedWilsonCovarianceDiagonal4_order_independent e e']

set_option maxHeartbeats 850000 in
theorem taggedWilsonProjectedCovariance_label_sum_le {I : Type} [Fintype I]
    (e : Fin 2 ≃ I) (f : Fin 4 ≃ I × Bool) (p M : ℕ) {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re)
    (m : V → ℂ) (G Q : V → ℂ[X]) {ε ρ γ δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (A : Ω → C(T,ℂ))
    (t : ℝ) (d : I → V) :
    let r := wilsonLogRadius ε t
    let τ := δ*r^2
    let X := wilsonLogSampleVertex hu huRe m G Q M (ρ := ρ) (γ := γ) hε hδ A t
    let F (n : I → Fin (M+1)) := wilsonSlotEndpointFamily (P := P) X d (fun v => (n v:ℕ))
    (∀ n, Continuous (F n) ∧ ∀ a z, F n (fun j => a+z j) = F n z) →
    (∑ n ∈ wilsonRetainedSlotDegrees I M, wilsonProjectedEndpointNorm f r p τ (F n)) ≤
      wilsonLogProjectedCap (P := P) p hu huRe m G Q M (ρ := ρ) (γ := γ) hε hδ A (k:=2) (by decide) t := by
  intro r τ X F hReg
  let e₀ := wilsonCanonicalEndpointOrder 2 (by decide)
  let E := e.prodCongr (Equiv.refl Bool)
  let g (n : Fin 2 → Fin (M+1)) :=
    wilsonProjectedEndpointNorm e₀ r p τ (wilsonSlotEndpointFamily (P := P) X (d ∘ e) (fun v => (n v:ℕ)))
  have hτ : 0 < τ := mul_pos hδ (sq_pos_of_pos (wilsonLogRadius_pos hε t))
  have hOrd (n : I → Fin (M+1)) : wilsonProjectedEndpointNorm f r p τ (F n) =
      wilsonProjectedEndpointNorm (e₀.trans E) r p τ (F n) :=
    taggedWilsonProjectedCovariance_order_independent f (e₀.trans E) r p hτ (F n) (hReg n).1 (hReg n).2
  have hRel (n : I → Fin (M+1)) : wilsonProjectedEndpointNorm (e₀.trans E) r p τ (F n) = g (n ∘ e) := by
    have hF : wilsonSlotEndpointFamily (P := P) X (d ∘ e) (fun v => ((n ∘ e) v:ℕ)) =
        (fun z : Fin 2 × Bool → T => F n (z ∘ E.symm)) :=
      funext (wilsonSlotEndpointFamily_reindex e X d (fun v => (n v:ℕ)))
    unfold g
    rw [hF, ← wilsonProjectedEndpointNorm_comp e₀ E r p τ (fun z : Fin 2×Bool → T => F n (z ∘ E.symm))]
    have hEqual : (fun z : I × Bool → T => F n ((z ∘ E) ∘ E.symm)) = F n := by
      funext z
      exact congrArg (F n) (funext fun j => congrArg z (E.apply_symm_apply j))
    exact congrArg (wilsonProjectedEndpointNorm (e₀.trans E) r p τ) hEqual.symm
  simp_rw [hOrd,hRel]
  rw [wilsonRetainedSlotDegrees_sum_relabel M e g]
  unfold wilsonLogProjectedCap
  refine le_iSup_of_le (d ∘ e) ?_
  simp only [wilsonMeanProjection_cov_radius,one_mul]
  rfl

set_option maxHeartbeats 850000 in
theorem taggedWilsonCovariance_daughter_caps {I E : Type} [Fintype I] [Fintype E]
    (e : Fin 2 ≃ I) (f : I × Bool ≃ E) (p M : ℕ) {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re)
    (m : V → ℂ) (G Q : V → ℂ[X]) {ε ρ γ δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (A : Ω → C(T,ℂ))
    (t : ℝ) (d : I → V) :
    let r := wilsonLogRadius ε t
    let τ := δ*r^2
    let X := wilsonLogSampleVertex hu huRe m G Q M (ρ := ρ) (γ := γ) hε hδ A t
    let F (n : I → Fin (M+1)) := wilsonSlotEndpointFamily (P := P) X d (fun v => (n v:ℕ))
    let D (n : I → Fin (M+1)) (z : E → T) := F n (z ∘ f)
    let e₀ := (wilsonCanonicalEndpointOrder 2 (by decide)).trans ((e.prodCongr (Equiv.refl Bool)).trans f)
    (∀ n, Continuous (F n) ∧ ∀ a z, F n (fun j => a+z j) = F n z) →
    (∀ (ℓ : Fin (Fintype.card I) → V) (n : Fin (Fintype.card I) → ℕ),
      let S := wilsonSlotEndpointFamily (P := P) X ℓ n
      Measurable S ∧ ∀ a z, S (fun j => a+z j) = S z) →
    (∑ n ∈ wilsonRetainedSlotDegrees I M, endpointAnchoredNorm r p (D n)) ≤
        wilsonLogArityCap (P := P) p hu huRe m G Q M (ρ := ρ) (γ := γ) hε hδ A 2 t ∧
    (∑ n ∈ wilsonRetainedSlotDegrees I M, wilsonProjectedEndpointNorm e₀ r p τ (D n)) ≤
        wilsonLogProjectedCap (P := P) p hu huRe m G Q M (ρ := ρ) (γ := γ) hε hδ A (k:=2) (by decide) t := by
  intro r τ X F D e₀ hReg hReg'
  have hCard : Fintype.card I = 2 := (Fintype.card_congr e).symm.trans (Fintype.card_fin 2)
  let e₂ := (wilsonCanonicalEndpointOrder 2 (by decide)).trans (e.prodCongr (Equiv.refl Bool))
  have hE : e₂.trans f = e₀ := by ext j; rfl
  have hFull (n : I → Fin (M+1)) : endpointAnchoredNorm r p (D n) = endpointAnchoredNorm r p (F n) := by
    have h := endpointAnchoredNorm_reindex (f (e 0,false)) f.symm r p (F n) (hReg n).1.measurable (hReg n).2
    simpa only [D, Equiv.symm_symm] using h
  constructor
  · simp_rw [hFull]
    have h := wilsonFiniteArityNorm_bound (P := P) (e 0) r p M X d hReg'
    unfold wilsonSlotEndpointNorm at h
    simpa only [hCard,wilsonMeanProjection_cov_radius,one_mul] using h
  · simp_rw [← hE, D, wilsonProjectedEndpointNorm_comp]
    exact taggedWilsonProjectedCovariance_label_sum_le e e₂ p M hu huRe m G Q hε hδ A t d hReg

def taggedWilsonTwoSlotEquiv4 {V : Type} (J : Finset V) (hJ : J.card = 1) :
    Fin 2 ≃ Option (WilsonBlockSlot J) :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_option,Fintype.card_coe,hJ])

set_option maxHeartbeats 850000 in
theorem taggedWilsonCovariance_degree_layout_caps [Fintype V] (v : V) (J : Finset V) (hv : v ∉ J)
    (hJ : J.card = 1) (leftPort : Bool) (p M : ℕ) {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re)
    (m : V → ℂ) (G Q : V → ℂ[X]) {ε ρ γ δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (A : Ω → C(T,ℂ))
    (t : ℝ) :
    let r := wilsonLogRadius ε t
    let τ := δ*r^2
    let X := wilsonLogSampleVertex hu huRe m G Q M (ρ := ρ) (γ := γ) hε hδ A t
    let μ := wilsonBlockInsertEquiv v J hv
    let e := taggedWilsonTwoSlotEquiv4 J hJ
    let f := if leftPort then wilsonLeftEndpointIndex J else wilsonRightEndpointIndex J
    let e₀ := (wilsonCanonicalEndpointOrder 2 (by decide)).trans ((e.prodCongr (Equiv.refl Bool)).trans f)
    let F (n : Option (WilsonBlockSlot J) → Fin (M+1)) :=
      wilsonSlotEndpointFamily (P := P) X (wilsonBinarySlotLabel v) (fun i => (n i:ℕ))
    let D (n : ↥(insert v J) → Fin (M+1)) (z : Option (WilsonBlockExterior J) → T) := F (n ∘ μ) (z ∘ f)
    (∀ n, Continuous (F n) ∧ ∀ a z, F n (fun j => a+z j) = F n z) →
    (∀ (ℓ : Fin (Fintype.card (Option (WilsonBlockSlot J))) → V)
      (n : Fin (Fintype.card (Option (WilsonBlockSlot J))) → ℕ),
      let S := wilsonSlotEndpointFamily (P := P) X ℓ n
      Measurable S ∧ ∀ a z, S (fun j => a+z j) = S z) →
    (∑ n ∈ wilsonRetainedSlotDegrees (↥(insert v J)) M, endpointAnchoredNorm r p (D n)) ≤
      wilsonLogArityCap (P := P) p hu huRe m G Q M (ρ := ρ) (γ := γ) hε hδ A 2 t ∧
    (∑ n ∈ wilsonRetainedSlotDegrees (↥(insert v J)) M, wilsonProjectedEndpointNorm e₀ r p τ (D n)) ≤
      wilsonLogProjectedCap (P := P) p hu huRe m G Q M (ρ := ρ) (γ := γ) hε hδ A (k:=2) (by decide) t := by
  intro r τ X μ e f e₀ F D hReg hReg'
  have h := taggedWilsonCovariance_daughter_caps (P := P) e f p M hu huRe m G Q hε hδ A t
    (wilsonBinarySlotLabel v) hReg hReg'
  constructor
  · have he := wilsonRetainedSlotDegrees_sum_relabel M μ
      (fun n => endpointAnchoredNorm r p (fun z => F n (z ∘ f)))
    unfold D
    rw [he]
    exact h.1
  · have he := wilsonRetainedSlotDegrees_sum_relabel M μ
      (fun n => wilsonProjectedEndpointNorm e₀ r p τ (fun z => F n (z ∘ f)))
    unfold D
    rw [he]
    exact h.2

set_option maxHeartbeats 650000 in
theorem taggedWilsonCovariance_diagonal_cap_sum (p : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {I J : Type} [Fintype I] {L r : ℝ} [Fact (0 < L)], 0 < r →
      ∀ (e : Fin 4 ≃ I) (S : Finset J) (F : J → (I → PAMTorus L) → ℂ),
      (∀ j ∈ S, Continuous (F j) ∧ ∀ a z, F j (fun k => a+z k) = F j z) →
      (∑ j ∈ S, endpointAnchoredNorm r p
        (taggedWilsonCovarianceDiagonal4 (L := L) e (δ*r^2) (∫ z, wilsonEndpointRelativeProfile e (F j) z))) ≤
        ENNReal.ofReal C * ∑ j ∈ S, endpointAnchoredNorm r p (F j) := by
  obtain ⟨C,hC,hDiag⟩ := taggedWilsonCovarianceDiagonal4_norm p hδ
  refine ⟨C,hC,?_⟩
  intro I J hI L r hL hr e S F hF
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  let b := ∫ z, wilsonEndpointRelativeProfile e (F j) z
  change endpointAnchoredNorm r p (taggedWilsonCovarianceDiagonal4 e (δ*r^2) b) ≤ _
  refine (hDiag hr e b).trans ?_
  rw [ENNReal.ofReal_mul hC,ofReal_norm_eq_enorm]
  exact mul_le_mul_left' (wilsonEndpointRelativeMass_norm_le e hr p (hF j hj).1 (hF j hj).2) _

end PAM4D
