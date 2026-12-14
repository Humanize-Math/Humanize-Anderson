import PAM4D.TaggedActualEndpointTail
import PAM4D.WilsonLocalMeanDecomposition

/-! Differentiated degreewise anchored covariance masses. -/

open Function MeasureTheory Finset
open scoped BigOperators Classical ContinuousMap Polynomial

noncomputable section
namespace PAM4D

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L

omit [IsProbabilityMeasure P] in
theorem wilsonLogArityCap_relabel_le {V J : Type} [Fintype V] [Fintype J] (e : J → V) {u : ℂ}
    (hu : ‖u‖ = 1) (huRe : 0 < u.re) (p : ℕ) (m : V → ℂ) (G Q : V → ℂ[X]) (M : ℕ)
    {ε ρ γ δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (A : Ω → C(T,ℂ)) (k : ℕ) (t : ℝ) :
    wilsonLogArityCap (P := P) p hu huRe (m ∘ e) (G ∘ e) (Q ∘ e) M
      (ρ := ρ) (γ := γ) hε hδ A k t ≤
      wilsonLogArityCap (P := P) p hu huRe m G Q M (ρ := ρ) (γ := γ) hε hδ A k t := by
  unfold wilsonLogArityCap wilsonFiniteArityNorm
  exact iSup_le fun f => le_iSup_of_le (e ∘ f) le_rfl

set_option maxHeartbeats 1500000 in
/-- Each original covariance degree has the anchored derivative of
the actual complete projected source. No tags have been identified
before taking this scalar derivative. -/
theorem taggedActualCovarianceDegreeMass4_hasDerivAt (hL : 1 ≤ L)
    (W : WhiteNoiseLaw (volume : Measure T) P) {φ : Coordinates 4 → ℝ}
    (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
    {B : ℝ} (hφM : Measurable (torusRealMollifier L φ)) (hB : ∀ a, |torusRealMollifier L φ a| ≤ B)
    (ξ : T → Ω → ℝ) (hξ : Measurable (uncurry ξ))
    (hVersion : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hB a))
    (A : Ω → C(T,ℂ)) (hA : ∀ᵐ ω ∂P, ∀ a, A ω a = (ξ a ω:ℂ))
    (hAM : StronglyMeasurable A) (hMom : ∀ d : ℕ, Integrable (fun ω => (1+‖A ω‖)^d) P)
    {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : Fin 2 → ℂ)
    {G Q : Fin 2 → ℂ[X]} (hG : ∀ i, VanishesBelow 1 (G i)) (hQ : ∀ i, VanishesBelow 2 (Q i))
    (M : ℕ) (n : Fin 2 → Fin (M+1)) (e : Fin 4 ≃ Fin 2×Bool)
    {ε ρ γ δ t : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) (hγ : 0 < γ) (hδ : 0 < δ)
    (ht : t < wilsonFullEnd ε ρ γ) (hCorner : t ≠ wilsonShortEnd ε ρ)
    (hθ : 0 < (u * (wilsonHeatTime ε ρ γ t : ℂ) -
      (2 * δ * wilsonRadius ρ γ (wilsonHeatTime ε ρ γ t) ^ 2 : ℝ)).re) :
    let F := wilsonLogEndpointDensity (P := P) hu huRe m G Q (fun _ => M) (fun v => (n v:ℕ))
      (ρ := ρ) (γ := γ) hε hδ A
    let D := wilsonLogEndpointSource (P := P) hu huRe m G Q (fun _ => M) (fun v => (n v:ℕ))
      (ρ := ρ) (γ := γ) hε hδ A
    HasDerivAt (fun v => ∫ z, wilsonEndpointRelativeProfile e (F v) z)
      (∫ z, wilsonEndpointRelativeProfile e (D t) z) t := by
  intro F D
  let r := wilsonLogRadius ε
  let s := wilsonHeatTime ε ρ γ
  let U (v : ℝ) := taggedPhysicalStochasticSlot4 (P := P) L hu huRe m G Q M n
    (fun _ => taggedStochasticCharacter4 L 0) (fun _ => taggedStochasticCharacter4 L 0)
    (fun _ => taggedStochasticCharacter4_integrable L 0) (fun _ => 0) A (s v)
  let hτ : 0 < δ*wilsonRadius ρ γ (s t)^2 := by rw [wilsonRadius_heatTime hε hρ hγ ht]; positivity
  let D₀ (z : TaggedCovarianceEndpoints4 L) := wilsonFrozenEndpointSource4 (P := P) hu huRe m G Q
    (fun _ => M) (fun i => (n i:ℕ)) hτ ρ γ δ (s t) A
    (fun i => taggedCovarianceExteriorLeft4 i z) (fun i => taggedCovarianceExteriorRight4 i z)
  have hDeriv : HasDerivAt U (∫ z, D₀ z) t :=
    taggedPhysicalStochasticSlot4_zero_hasDerivAt_frozen_source hu huRe m hG hQ M n A hAM hMom hε hρ hγ hδ ht hCorner hθ
  have hD₀ : (∫ z, D₀ z) = ∫ z, D t z := by
    rw [← taggedCovarianceEndpointArrayEquiv4_measurePreserving.integral_comp' (D t)]
    apply integral_congr_ae
    refine .of_forall fun z => ?_
    let x := taggedCovarianceEndpointArrayEquiv4 z
    change D₀ z = D t x
    have h := wilsonLogEndpointSource_eq_split (P := P) hu huRe m hG hQ (fun _ => M) (fun i => (n i:ℕ))
      (fun i => Nat.le_of_lt_succ (n i).isLt) A hAM hMom x hε hρ hγ hδ ht hCorner hθ
    dsimp only at h
    unfold D
    rw [h]
    unfold D₀ wilsonFrozenEndpointSource4 wilsonEndpointSourceWithConnector4
    have hRadius := wilsonRadius_heatTime hε hρ hγ ht
    simp only [s, r, hRadius,wilsonUpwardEndpointFamily_apply,wilsonLeftEndpointFamily_apply,
      wilsonRightEndpointFamily_apply,x,taggedCovarianceEndpointArrayEquiv4_left,taggedCovarianceEndpointArrayEquiv4_right]
    apply Finset.sum_congr rfl
    intro i _
    apply integral_congr_ae
    refine .of_forall fun q => ?_
    apply Finset.sum_congr rfl
    intro j _
    congr 2
    rw [← Finset.sum_attach]
  have hReg := wilsonLogEndpointSource_continuous_stationary_even hL W hφ hcφ hφM hB ξ hξ hVersion A hA hAM hMom
    hu huRe m hG hQ (fun _ => M) (fun i => (n i:ℕ)) (fun i => Nat.le_of_lt_succ (n i).isLt)
    hε hγ hδ ht (0 : Fin 2)
  have hDM : (∫ z, D t z) = (L^4:ℝ) • ∫ z, wilsonEndpointRelativeProfile e (D t) z :=
    (wilsonEndpointRelativeMass_eq_global e (D t) hReg.1 hReg.2.1).symm
  rw [hD₀,hDM] at hDeriv
  have hUF (v : ℝ) : U v = (L^4:ℝ) • ∫ z, wilsonEndpointRelativeProfile e (F v) z := by
    have hτv : 0 < δ*(r v)^2 := mul_pos hδ (sq_pos_of_pos (wilsonLogRadius_pos hε v))
    have hf := wilsonLogEndpointDensity_continuous_stationary_even hL W hφ hcφ hφM hB ξ hξ hVersion A hA
      hu huRe m hG hQ (fun _ => M) (fun i => (n i:ℕ)) (ρ := ρ) (γ := γ) hε hδ (0:Fin 2) v
    let X (z : Fin 2×Bool → T) := F v z
    have he : U v = ∫ z, X z := by
      unfold U
      rw [← taggedIntegratedEndpointCovariance4_eq_stochasticSlot_zero hu huRe m G Q M n hτv A hAM hMom (s v)]
      rw [← taggedCovarianceEndpointArrayEquiv4_measurePreserving.integral_comp' X]
      unfold taggedIntegratedEndpointCovariance4 X F wilsonLogEndpointDensity wilsonStochasticEndpointPath wilsonSampleEndpointPath
      simp only [taggedCovarianceEndpointArrayEquiv4_left,taggedCovarianceEndpointArrayEquiv4_right]
      rfl
    exact he.trans (wilsonEndpointRelativeMass_eq_global e (F v) hf.1 hf.2.1).symm
  have hLV : (L^4:ℝ) ≠ 0 := pow_ne_zero _ (Fact.out : 0 < L).ne'
  have h := hDeriv.const_smul ((L^4:ℝ)⁻¹)
  rw [smul_smul,inv_mul_cancel₀ hLV,one_smul] at h
  refine h.congr_of_eventuallyEq (.of_forall fun v => ?_)
  change (∫ z, wilsonEndpointRelativeProfile e (F v) z) = (L^4:ℝ)⁻¹ • U v
  rw [hUF,smul_smul,inv_mul_cancel₀ hLV,one_smul]

set_option maxHeartbeats 1300000 in
/-- Absolute retained covariance masses and their derivatives are
bounded before any identifications of the two slot tags. -/
theorem taggedActualCovarianceDegreeMass4_caps (p : ℕ) {ρ γ δ c : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hγ : 0 < γ) (hδ : 0 < δ) (hc : 0 < c) (hc₁ : c ≤ 1)
    (hSmall : 2*δ*(Real.exp (2*γ))^2 ≤ c/2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {V : Type} [Fintype V] {L : ℝ} [Fact (0 < L)] {B : ℝ} (hL : 1 ≤ L)
      (W : WhiteNoiseLaw (volume : Measure (PAMTorus L)) P) {φ : Coordinates 4 → ℝ}
      (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
      (hφM : Measurable (torusRealMollifier L φ)) (hB : ∀ a, |torusRealMollifier L φ a| ≤ B)
      (ξ : PAMTorus L → Ω → ℝ) (hξ : Measurable (uncurry ξ))
      (hVersion : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hB a))
      (A : Ω → C(PAMTorus L,ℂ)) (hA : ∀ᵐ ω ∂P, ∀ a, A ω a = (ξ a ω:ℂ))
      (hAM : StronglyMeasurable A) (hMom : ∀ d : ℕ, Integrable (fun ω => (1+‖A ω‖)^d) P)
      {u : ℂ} (hu : ‖u‖ = 1) (huSector : c ≤ u.re) (m : V → ℂ) (hm : ∀ i, 1 ≤ (m i*u).re)
      {G Q : V → ℂ[X]} (hG : ∀ i, VanishesBelow 1 (G i)) (hQ : ∀ i, VanishesBelow 2 (Q i))
      (M : ℕ) {ε t : ℝ} (hε : 0 < ε) (ht : t < wilsonFullEnd ε ρ γ) (hCorner : t ≠ wilsonShortEnd ε ρ)
      (d : Fin 2 → V) (E : Fin 4 ≃ Fin 2×Bool),
      let huRe := hc.trans_le huSector
      let Y := wilsonLogArityCap (P := P) p hu huRe m G Q M (ρ := ρ) (γ := γ) hε hδ A
      let F (n : Fin 2 → Fin (M+1)) := wilsonLogEndpointDensity (P := P) hu huRe (m ∘ d) (G ∘ d) (Q ∘ d)
        (fun _ => M) (fun i => (n i:ℕ)) (ρ := ρ) (γ := γ) hε hδ A t
      let D (n : Fin 2 → Fin (M+1)) := wilsonLogEndpointSource (P := P) hu huRe (m ∘ d) (G ∘ d) (Q ∘ d)
        (fun _ => M) (fun i => (n i:ℕ)) (ρ := ρ) (γ := γ) hε hδ A t
      (∑ n ∈ wilsonRetainedSlotDegrees (Fin 2) M, ‖∫ z, wilsonEndpointRelativeProfile E (F n) z‖ₑ) ≤ Y 2 t ∧
      (∑ n ∈ wilsonRetainedSlotDegrees (Fin 2) M, ‖∫ z, wilsonEndpointRelativeProfile E (D n) z‖ₑ) ≤
        ENNReal.ofReal C*(Y 3 t+2*(Y 1 t*Y 2 t)) := by
  obtain ⟨C,hC,hCap⟩ := wilsonLogEndpointSource_retained_arity_bound (P := P) p hρ hρ₁ hγ hδ hc hc₁ hSmall
  refine ⟨2*C,by positivity,?_⟩
  intro V hV L hL₀ B hL W φ hφ hcφ hφM hB ξ hξ hVersion A hA hAM hMom u hu huSector m hm G Q hG hQ M ε t hε ht hCorner
    d E huRe Y F D
  let r := wilsonLogRadius ε t
  have hr : 0 < r := wilsonLogRadius_pos hε t
  have hScale : aritySpatialScale r 2 = 1 := by norm_num [aritySpatialScale,Real.rpow_zero]
  have hF (n : Fin 2 → Fin (M+1)) := wilsonLogEndpointDensity_continuous_stationary_even hL W hφ hcφ hφM hB ξ hξ
    hVersion A hA hu huRe (m ∘ d) (fun i => hG (d i)) (fun i => hQ (d i)) (fun _ => M) (fun i => (n i:ℕ))
    (ρ := ρ) (γ := γ) hε hδ (0:Fin 2) t
  have hD (n : Fin 2 → Fin (M+1)) := wilsonLogEndpointSource_continuous_stationary_even hL W hφ hcφ hφM hB ξ hξ
    hVersion A hA hAM hMom hu huRe (m ∘ d) (fun i => hG (d i)) (fun i => hQ (d i)) (fun _ => M) (fun i => (n i:ℕ))
    (fun i => Nat.le_of_lt_succ (n i).isLt) hε hγ hδ ht (0:Fin 2)
  have hY {I : Type} [Fintype I] (root : I) (f : I → Fin 2) :
      (∑ n ∈ wilsonRetainedSlotDegrees I M, wilsonSlotEndpointNorm (P := P) r p
        (wilsonLogSampleVertex hu huRe (m ∘ d) (G ∘ d) (Q ∘ d) M (ρ := ρ) (γ := γ) hε hδ A t)
          f (fun i => (n i:ℕ))) ≤ Y (Fintype.card I) t :=
    (wilsonLogArityCap_bounds (P := P) p M hL W hφ hcφ hφM hB ξ hξ hVersion A hA hu huRe (m ∘ d)
      (fun i => hG (d i)) (fun i => hQ (d i)) hε hδ t root f (ρ := ρ) (γ := γ)).trans
      (wilsonLogArityCap_relabel_le d hu huRe p m G Q M (ρ := ρ) (γ := γ) hε hδ A _ _)
  constructor
  · refine (Finset.sum_le_sum fun n _ => wilsonEndpointRelativeMass_norm_le E hr p (hF n).1 (hF n).2.1).trans ?_
    have h := hY (0 : Fin 2) id
    simpa only [wilsonSlotEndpointNorm,Fintype.card_fin,hScale,one_mul] using h
  · refine (Finset.sum_le_sum fun n _ => wilsonEndpointRelativeMass_norm_le E hr p (hD n).1 (hD n).2.1).trans ?_
    have h := hCap hL W hφ hcφ hφM hB ξ hξ hVersion A hA hAM hMom hu huSector (m ∘ d) (fun i => hm (d i))
      (fun i => hG (d i)) (fun i => hQ (d i)) M hε ht hCorner (0:Fin 2) (fun k => Y k t) (fun root f => hY root f)
    have h' : (∑ n ∈ wilsonRetainedSlotDegrees (Fin 2) M, endpointAnchoredNorm r p (D n)) ≤
        ENNReal.ofReal C*2*(Y 3 t+(Y 1 t*Y 2 t+Y 2 t*Y 1 t)) := by
      change (∑ n ∈ wilsonRetainedSlotDegrees (Fin 2) M, aritySpatialScale r (Fintype.card (Fin 2)) *
        endpointAnchoredNorm r p (D n)) ≤ _ at h
      simpa [hScale,Finset.sum_range_succ,← mul_assoc,add_comm,add_left_comm,add_assoc] using h
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),show ENNReal.ofReal (2:ℝ) = 2 by norm_num]
    exact h'.trans_eq (by ring)

end PAM4D
