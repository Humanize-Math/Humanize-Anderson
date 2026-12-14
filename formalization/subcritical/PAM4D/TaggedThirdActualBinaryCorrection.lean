import PAM4D.TaggedThirdCovarianceCaps
import PAM4D.TaggedThirdWilsonPlacement
import PAM4D.TaggedSingletonRegroup

/-!
# Actual degree coordinates of the third covariance–covariance correction
-/

open Function MeasureTheory Finset
open scoped BigOperators Classical ContinuousMap Polynomial ENNReal

noncomputable section
namespace PAM4D

variable {Ω V : Type} [MeasurableSpace Ω] {P : Measure Ω} [Fintype V] {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L

def taggedWilsonLeftDegreeProfile4 (X : V → ℕ → T → T → Ω → ℂ) {M : ℕ} (i : V) (J : Finset V)
    (n : ↥(insert i J) → Fin (M+1)) : (Option (WilsonBlockExterior J) → T) → ℂ :=
  wilsonLeftEndpointFamily (P := P) X i (taggedDaughterLift4 n) (n ⟨i,Finset.mem_insert_self _ _⟩ : ℕ) J

def taggedWilsonRightDegreeProfile4 (X : V → ℕ → T → T → Ω → ℂ) {M : ℕ} (i : V) (J : Finset V)
    (n : ↥(insert i J) → Fin (M+1)) : (Option (WilsonBlockExterior J) → T) → ℂ :=
  wilsonRightEndpointFamily (P := P) X i (taggedDaughterLift4 n) (n ⟨i,Finset.mem_insert_self _ _⟩ : ℕ) J

omit [Fact (0 < L)] in
theorem taggedWilsonLeftDegreeProfile4_binary (X : V → ℕ → T → T → Ω → ℂ) (M : ℕ) (i : V)
    (B : WilsonEndpointSplit i) (w : TaggedBinaryDegreeIndex M i) :
    taggedWilsonLeftDegreeProfile4 (P := P) X i B.1 (taggedBinaryDegreePair M i B.1 w).1 =
      wilsonLeftEndpointFamily (P := P) X i (fun v => (w.1 v:ℕ)) w.2.1.1 B.1 := by
  unfold taggedWilsonLeftDegreeProfile4
  have hr := wilsonBinaryDegree_left_apply M i (wilsonBlock_not_root i B) w (none : Option (WilsonBlockSlot B.1))
  change (((taggedBinaryDegreePair M i B.1 w).1 ⟨i,Finset.mem_insert_self _ _⟩):ℕ) = w.2.1.1 at hr
  rw [hr]
  apply wilsonLeftEndpointFamily_congr_degree4
  intro v hv
  have h := wilsonBinaryDegree_left_apply M i (wilsonBlock_not_root i B) w (some ⟨v,hv⟩)
  simpa only [taggedDaughterLift4, dif_pos (Finset.mem_insert_of_mem hv)] using h

omit [Fact (0 < L)] in
theorem taggedWilsonRightDegreeProfile4_binary (X : V → ℕ → T → T → Ω → ℂ) (M : ℕ) (i : V)
    (B : WilsonEndpointSplit i) (w : TaggedBinaryDegreeIndex M i) :
    taggedWilsonRightDegreeProfile4 (P := P) X i (hierarchyRemaining i \ B.1) (taggedBinaryDegreePair M i B.1 w).2 =
      wilsonRightEndpointFamily (P := P) X i (fun v => (w.1 v:ℕ)) w.2.1.2 (hierarchyRemaining i \ B.1) := by
  unfold taggedWilsonRightDegreeProfile4
  have hr := wilsonBinaryDegree_right_apply M i B.1 w (wilsonComplement_not_root i B.1)
    (none : Option (WilsonBlockSlot (hierarchyRemaining i \ B.1)))
  change (((taggedBinaryDegreePair M i B.1 w).2 ⟨i,Finset.mem_insert_self _ _⟩):ℕ) = w.2.1.2 at hr
  rw [hr]
  apply wilsonRightEndpointFamily_congr_degree4
  intro v hv
  have h := wilsonBinaryDegree_right_apply M i B.1 w (wilsonComplement_not_root i B.1) (some ⟨v,hv⟩)
  simpa only [taggedDaughterLift4, dif_pos (Finset.mem_insert_of_mem hv)] using h

set_option maxHeartbeats 2500000 in
/-- The complete actual parent correction for one `(2,2)` placement is
bounded by the products of the physical full and complementary daughter
caps. All degree allocations are the original retained ones. -/
theorem taggedThirdBinary22_Wilson_retained_correction_norm (M p : ℕ) {r τ : ℝ}
    (hr : 0 < r) (hτ : 0 < τ) (i : V) (B : WilsonEndpointSplit i) (H : T → ℂ) (hH : Continuous H)
    (X : V → ℕ → T → T → Ω → ℂ)
    (eL : Fin 4 ≃ Option (WilsonBlockExterior B.1)) (eR : Fin 4 ≃ Option (WilsonBlockExterior (hierarchyRemaining i \ B.1)))
    (hFL : ∀ a, Continuous (taggedWilsonLeftDegreeProfile4 (P := P) X (M := M) i B.1 a))
    (hFR : ∀ b, Continuous (taggedWilsonRightDegreeProfile4 (P := P) X (M := M) i (hierarchyRemaining i \ B.1) b))
    (hSL : ∀ a x z, taggedWilsonLeftDegreeProfile4 (P := P) X (M := M) i B.1 a (fun j => x+z j) =
      taggedWilsonLeftDegreeProfile4 (P := P) X (M := M) i B.1 a z)
    (hSR : ∀ b x z, taggedWilsonRightDegreeProfile4 (P := P) X (M := M) i (hierarchyRemaining i \ B.1) b (fun j => x+z j) =
      taggedWilsonRightDegreeProfile4 (P := P) X (M := M) i (hierarchyRemaining i \ B.1) b z)
    (C : ℝ≥0∞) (hC : ENNReal.ofReal (r⁻¹^2) * (∫⁻ d : T, compactTorusHeatWeight L r p d * ‖H d‖ₑ) ≤ C) :
    let F := taggedWilsonLeftDegreeProfile4 (P := P) X (M := M) i B.1
    let G := taggedWilsonRightDegreeProfile4 (P := P) X (M := M) i (hierarchyRemaining i \ B.1)
    let F₀ (a : ↥(insert i B.1) → Fin (M+1)) : (Option (WilsonBlockExterior B.1) → T) → ℂ :=
      taggedWilsonCovarianceDiagonal4 eL τ (∫ z, wilsonEndpointRelativeProfile eL (F a) z)
    let G₀ (b : ↥(insert i (hierarchyRemaining i \ B.1)) → Fin (M+1)) :
        (Option (WilsonBlockExterior (hierarchyRemaining i \ B.1)) → T) → ℂ :=
      taggedWilsonCovarianceDiagonal4 eR τ (∫ z, wilsonEndpointRelativeProfile eR (G b) z)
    let S₁ := wilsonRetainedSlotDegrees (↥(insert i B.1)) M
    let S₂ := wilsonRetainedSlotDegrees (↥(insert i (hierarchyRemaining i \ B.1))) M
    let a (w : TaggedBinaryDegreeIndex M i) := (taggedBinaryDegreePair M i B.1 w).1
    let b (w : TaggedBinaryDegreeIndex M i) := (taggedBinaryDegreePair M i B.1 w).2
    let R (w : TaggedBinaryDegreeIndex M i) (z : WilsonBlockExterior B.1 ⊕ WilsonBlockExterior (hierarchyRemaining i \ B.1) → T) :=
      @endpointBinarySource L _ (WilsonBlockExterior B.1) (WilsonBlockExterior (hierarchyRemaining i \ B.1))
          (F (a w)) (G (b w)) H z -
        @endpointBinarySource L _ (WilsonBlockExterior B.1) (WilsonBlockExterior (hierarchyRemaining i \ B.1))
          (F₀ (a w)) (G₀ (b w)) H z
    let e := wilsonBinaryExteriorIndex i B.1 (Finset.mem_powerset.mp B.2)
    (∑ w ∈ wilsonRetainedSplitDegrees M i, aritySpatialScale r 3 * endpointAnchoredNorm r p (fun z : V×Bool → T => R w (z ∘ e))) ≤
      C * ((∑ a ∈ S₁, endpointAnchoredNorm r p (F a)) * (∑ b ∈ S₂, wilsonProjectedEndpointNorm eR r p τ (G b)) +
        (∑ a ∈ S₁, wilsonProjectedEndpointNorm eL r p τ (F a)) * ∑ b ∈ S₂, endpointAnchoredNorm r p (G₀ b)) := by
  intro F G F₀ G₀ S₁ S₂ a b R e
  have hF₀ (a) : Continuous (F₀ a) := taggedWilsonCovarianceDiagonal4_continuous eL hτ _
  have hG₀ (b) : Continuous (G₀ b) := taggedWilsonCovarianceDiagonal4_continuous eR hτ _
  have hS₀F (a) x z : F₀ a (fun j => x+z j) = F₀ a z := taggedWilsonCovarianceDiagonal4_stationary eL τ _ x z
  have hS₀G (b) x z : G₀ b (fun j => x+z j) = G₀ b z := taggedWilsonCovarianceDiagonal4_stationary eR τ _ x z
  have hRC (w : TaggedBinaryDegreeIndex M i) : Continuous (R w) :=
    (endpointBinarySource_continuous4 _ _ _ (hFL _) (hFR _) hH).sub
      (endpointBinarySource_continuous4 _ _ _ (hF₀ _) (hG₀ _) hH)
  have hRS (w : TaggedBinaryDegreeIndex M i) (x z) : R w (fun j => x+z j) = R w z := by
    unfold R
    rw [endpointBinarySource_stationary _ _ _ (hSL _) (hSR _),endpointBinarySource_stationary _ _ _ (hS₀F _) (hS₀G _)]
  have hIndex (w : TaggedBinaryDegreeIndex M i) : endpointAnchoredNorm r p (fun z => R w (z ∘ e)) = endpointAnchoredNorm r p (R w) := by
    have h := endpointAnchoredNorm_reindex (i,false) e.symm r p (R w) (hRC w).measurable (hRS w)
    simpa only [Equiv.symm_symm] using h
  change (∑ w ∈ wilsonRetainedSplitDegrees M i, aritySpatialScale r 3 * endpointAnchoredNorm r p (fun z => R w (z ∘ e))) ≤ _
  simp_rw [hIndex]
  have h := taggedThirdBinary22_retained_correction_norm M p hr i B.1 (none : WilsonBlockExterior B.1) H hH
    F F₀ G G₀ hFL hF₀ hFR hG₀ hSL hS₀F hSR hS₀G C hC
  have hPL (a) : endpointAnchoredNorm r p (F a-F₀ a) = wilsonProjectedEndpointNorm eL r p τ (F a) :=
    taggedWilsonCovarianceDiagonal4_sub_projected eL hτ p (F a) (hFL a) (hSL a)
  have hPR (b) : endpointAnchoredNorm r p (G b-G₀ b) = wilsonProjectedEndpointNorm eR r p τ (G b) :=
    taggedWilsonCovarianceDiagonal4_sub_projected eR hτ p (G b) (hFR b) (hSR b)
  simpa only [hPL,hPR,R] using h

set_option maxHeartbeats 850000 in
theorem taggedWilsonLeftDegreeProfile4_endpoint (X : V → ℕ → T → T → Ω → ℂ) {M : ℕ}
    (i : V) (J : Finset V) (hi : i ∉ J) (n : ↥(insert i J) → Fin (M+1)) :
    taggedWilsonLeftDegreeProfile4 (P := P) X i J n = fun z =>
      wilsonSlotEndpointFamily (P := P) X (wilsonBinarySlotLabel i) (fun v => (n (wilsonBlockInsertEquiv i J hi v):ℕ))
        (z ∘ wilsonLeftEndpointIndex J) := by
  funext z
  unfold taggedWilsonLeftDegreeProfile4 wilsonLeftEndpointFamily wilsonSlotEndpointFamily
  apply congrArg (fun F => wilsonEndpointFamily (P := P) F (z ∘ wilsonLeftEndpointIndex J))
  funext v
  rcases v with (_ | j)
  · rfl
  · simp only [wilsonBinarySlotLabel,Option.elim_some,wilsonBlockInsertEquiv,Equiv.coe_fn_mk,
      taggedDaughterLift4,dif_pos (Finset.mem_insert_of_mem j.2)]

set_option maxHeartbeats 850000 in
theorem taggedWilsonRightDegreeProfile4_endpoint (X : V → ℕ → T → T → Ω → ℂ) {M : ℕ}
    (i : V) (J : Finset V) (hi : i ∉ J) (n : ↥(insert i J) → Fin (M+1)) :
    taggedWilsonRightDegreeProfile4 (P := P) X i J n = fun z =>
      wilsonSlotEndpointFamily (P := P) X (wilsonBinarySlotLabel i) (fun v => (n (wilsonBlockInsertEquiv i J hi v):ℕ))
        (z ∘ wilsonRightEndpointIndex J) := by
  funext z
  unfold taggedWilsonRightDegreeProfile4 wilsonRightEndpointFamily wilsonSlotEndpointFamily
  apply congrArg (fun F => wilsonEndpointFamily (P := P) F (z ∘ wilsonRightEndpointIndex J))
  funext v
  rcases v with (_ | j)
  · rfl
  · simp only [wilsonBinarySlotLabel,Option.elim_some,wilsonBlockInsertEquiv,Equiv.coe_fn_mk,
      taggedDaughterLift4,dif_pos (Finset.mem_insert_of_mem j.2)]

set_option maxHeartbeats 1500000 in
theorem taggedThirdBinary22_Wilson_lognorm_le [IsProbabilityMeasure P] (p : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L : ℝ} [Fact (0 < L)] {B : ℝ} (hL : 1 ≤ L)
      (W : WhiteNoiseLaw (volume : Measure (PAMTorus L)) P) {φ : Coordinates 4 → ℝ}
      (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
      (hφM : Measurable (torusRealMollifier L φ)) (hB : ∀ a, |torusRealMollifier L φ a| ≤ B)
      (ξ : PAMTorus L → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
      (hVersion : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hB a))
      (A : Ω → C(PAMTorus L,ℂ)) (hA : ∀ᵐ ω ∂P, ∀ a, A ω a = (ξ a ω:ℂ))
      {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : V → ℂ)
      {G Q : V → ℂ[X]} (hG : ∀ i, VanishesBelow 1 (G i)) (hQ : ∀ i, VanishesBelow 2 (Q i))
      (M : ℕ) {ε ρ γ : ℝ} (hε : 0 < ε) (t : ℝ) (i : V) (J : WilsonEndpointSplit i)
      (hJ₁ : J.1.card = 1) (hJ₂ : (hierarchyRemaining i \ J.1).card = 1)
      (H : PAMTorus L → ℂ) (hH : Continuous H),
      let r := wilsonLogRadius ε t
      let τ := δ*r^2
      let X := wilsonLogSampleVertex hu huRe m G Q M (ρ := ρ) (γ := γ) hε hδ A t
      let Y := wilsonLogArityCap (P := P) p hu huRe m G Q M (ρ := ρ) (γ := γ) hε hδ A 2 t
      let Z := wilsonLogProjectedCap (P := P) p hu huRe m G Q M (ρ := ρ) (γ := γ) hε hδ A (k:=2) (by decide) t
      let E₁ := taggedWilsonTwoSlotEquiv4 J.1 hJ₁
      let E₂ := taggedWilsonTwoSlotEquiv4 (hierarchyRemaining i \ J.1) hJ₂
      let e₀ := wilsonCanonicalEndpointOrder 2 (by decide)
      let e₁ := e₀.trans ((E₁.prodCongr (Equiv.refl Bool)).trans (wilsonLeftEndpointIndex J.1))
      let e₂ := e₀.trans ((E₂.prodCongr (Equiv.refl Bool)).trans (wilsonRightEndpointIndex (hierarchyRemaining i \ J.1)))
      let F := taggedWilsonLeftDegreeProfile4 (P := P) X (M := M) i J.1
      let G' := taggedWilsonRightDegreeProfile4 (P := P) X (M := M) i (hierarchyRemaining i \ J.1)
      let F₀ (a : ↥(insert i J.1) → Fin (M+1)) :=
        taggedWilsonCovarianceDiagonal4 (L := L) e₁ τ (∫ z, wilsonEndpointRelativeProfile e₁ (F a) z)
      let G₀ (b : ↥(insert i (hierarchyRemaining i \ J.1)) → Fin (M+1)) :=
        taggedWilsonCovarianceDiagonal4 (L := L) e₂ τ (∫ z, wilsonEndpointRelativeProfile e₂ (G' b) z)
      let a (w : TaggedBinaryDegreeIndex M i) := (taggedBinaryDegreePair M i J.1 w).1
      let b (w : TaggedBinaryDegreeIndex M i) := (taggedBinaryDegreePair M i J.1 w).2
      let R (w : TaggedBinaryDegreeIndex M i)
          (z : WilsonBlockExterior J.1 ⊕ WilsonBlockExterior (hierarchyRemaining i \ J.1) → PAMTorus L) :=
        @endpointBinarySource L _ (WilsonBlockExterior J.1) (WilsonBlockExterior (hierarchyRemaining i \ J.1))
          (F (a w)) (G' (b w)) H z -
        @endpointBinarySource L _ (WilsonBlockExterior J.1) (WilsonBlockExterior (hierarchyRemaining i \ J.1))
          (F₀ (a w)) (G₀ (b w)) H z
      let e := wilsonBinaryExteriorIndex i J.1 (Finset.mem_powerset.mp J.2)
      ∀ C₀ : ℝ≥0∞, ENNReal.ofReal (r⁻¹^2) * (∫⁻ d : PAMTorus L, compactTorusHeatWeight L r p d * ‖H d‖ₑ) ≤ C₀ →
      (∑ w ∈ wilsonRetainedSplitDegrees M i, aritySpatialScale r 3 * endpointAnchoredNorm r p
        (fun z : V×Bool → PAMTorus L => R w (z ∘ e))) ≤ C₀ * ENNReal.ofReal C * (Y*Z) := by
  obtain ⟨D,hD,hDiag⟩ := taggedWilsonCovariance_diagonal_cap_sum p hδ
  refine ⟨1+D,by positivity,?_⟩
  intro L hL₀ B hL W φ hφ hcφ hφM hB ξ hξ hVersion A hA u hu huRe m G Q hG hQ M ε ρ γ hε t i J hJ₁ hJ₂ H hH
    r τ X Y Z E₁ E₂ e₀ e₁ e₂ F G' F₀ G₀ a b R e C₀ hC₀
  have hr : 0 < r := wilsonLogRadius_pos hε t
  have hτ : 0 < τ := mul_pos hδ (sq_pos_of_pos hr)
  have hReg {I E : Type} [Fintype I] (root : I) (d : I → V) (e : I×Bool → E) (n : I → ℕ) :
      let f (z : E → PAMTorus L) := wilsonSlotEndpointFamily (P := P) X d n (z ∘ e)
      Measurable f ∧ Continuous f ∧ ∀ a z, f (fun j => a+z j) = f z :=
    wilsonEndpointFamily_actual_regular root d e hL W hφ hcφ hφM hB ξ hξ hVersion A hA hu huRe m hτ
      (wilsonHeatTime ε ρ γ t) hG hQ (fun _ => M) n
  have hFL (n) : Continuous (F n) ∧ ∀ a z, F n (fun v => a+z v) = F n z := by
    unfold F
    rw [taggedWilsonLeftDegreeProfile4_endpoint X i J.1 (wilsonBlock_not_root i J) n]
    exact (hReg none (wilsonBinarySlotLabel i) (wilsonLeftEndpointIndex J.1) _).2
  have hFR (n) : Continuous (G' n) ∧ ∀ a z, G' n (fun v => a+z v) = G' n z := by
    unfold G'
    rw [taggedWilsonRightDegreeProfile4_endpoint X i (hierarchyRemaining i \ J.1) (wilsonComplement_not_root i J.1) n]
    exact (hReg none (wilsonBinarySlotLabel i) (wilsonRightEndpointIndex (hierarchyRemaining i \ J.1)) _).2
  have hA₁ (S : Finset V) (n : Option (WilsonBlockSlot S) → Fin (M+1)) :=
    (hReg none (wilsonBinarySlotLabel (A := S) i) (id : Option (WilsonBlockSlot S)×Bool → _) (fun v => (n v:ℕ))).2
  have hA₂ (S : Finset V) (d : Fin (Fintype.card (Option (WilsonBlockSlot S))) → V)
      (n : Fin (Fintype.card (Option (WilsonBlockSlot S))) → ℕ) :
      let Z := wilsonSlotEndpointFamily (P := P) X d n
      Measurable Z ∧ ∀ a z, Z (fun j => a+z j) = Z z := by
    let root : Fin (Fintype.card (Option (WilsonBlockSlot S))) := ⟨0, Fintype.card_pos_iff.mpr ⟨none⟩⟩
    exact ⟨(hReg root d (id : _×Bool → _×Bool) n).1,(hReg root d (id : _×Bool → _×Bool) n).2.2⟩
  have hL₁ : (∑ n ∈ wilsonRetainedSlotDegrees (↥(insert i J.1)) M, endpointAnchoredNorm r p (F n)) ≤ Y ∧
      (∑ n ∈ wilsonRetainedSlotDegrees (↥(insert i J.1)) M, wilsonProjectedEndpointNorm e₁ r p τ (F n)) ≤ Z := by
    simp only [F,taggedWilsonLeftDegreeProfile4_endpoint X i J.1 (wilsonBlock_not_root i J)]
    exact taggedWilsonCovariance_degree_layout_caps (P := P) i J.1 (wilsonBlock_not_root i J) hJ₁ true p M hu huRe
      m G Q (ρ := ρ) (γ := γ) hε hδ A t (hA₁ J.1) (hA₂ J.1)
  have hR₁ : (∑ n ∈ wilsonRetainedSlotDegrees (↥(insert i (hierarchyRemaining i \ J.1))) M,
      endpointAnchoredNorm r p (G' n)) ≤ Y ∧
      (∑ n ∈ wilsonRetainedSlotDegrees (↥(insert i (hierarchyRemaining i \ J.1))) M,
        wilsonProjectedEndpointNorm e₂ r p τ (G' n)) ≤ Z := by
    simp only [G',taggedWilsonRightDegreeProfile4_endpoint X i (hierarchyRemaining i \ J.1) (wilsonComplement_not_root i J.1)]
    exact taggedWilsonCovariance_degree_layout_caps (P := P) i (hierarchyRemaining i \ J.1)
      (wilsonComplement_not_root i J.1) hJ₂ false p M hu huRe m G Q (ρ := ρ) (γ := γ) hε hδ A t
      (hA₁ (hierarchyRemaining i \ J.1)) (hA₂ (hierarchyRemaining i \ J.1))
  have hR₀ := (hDiag hr e₂ (wilsonRetainedSlotDegrees (↥(insert i (hierarchyRemaining i \ J.1))) M) G'
    (fun n _ => hFR n)).trans (mul_le_mul_left' hR₁.1 _)
  have hCorr := taggedThirdBinary22_Wilson_retained_correction_norm (P := P) M p hr hτ i J H hH X e₁ e₂
    (fun n => (hFL n).1) (fun n => (hFR n).1) (fun n => (hFL n).2) (fun n => (hFR n).2) C₀ hC₀
  refine hCorr.trans ((mul_le_mul_left' (add_le_add (mul_le_mul' hL₁.1 hR₁.2) (mul_le_mul' hL₁.2 hR₀)) _).trans_eq ?_)
  rw [ENNReal.ofReal_add zero_le_one hD,ENNReal.ofReal_one]
  ring

end PAM4D
