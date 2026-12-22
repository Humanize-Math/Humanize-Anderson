import PAM4D.UVSectorProfileNorm
import PAM4D.UVAbsoluteSlotGrouped
import PAM4D.UVSectorEndpointRegularity
import PAM4D.UVCompleteEntryNorm

/-!
# Sectorial ultraviolet entry in the absolute norm over slot degrees
-/

open Function MeasureTheory Finset Polynomial
open scoped BigOperators Classical ContinuousMap Polynomial ENNReal NNReal

noncomputable section

namespace PAM4D

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

set_option maxHeartbeats 1300000 in
/-- Bound the actual ultraviolet density in its absolute slot norm,
with the option to omit the lowest connected degree and Wick class. -/
theorem uvArityIndependentSectorAbsoluteWhiteEndpoints4_weighted_classBound (p : ℕ) (includeLeading : Bool) {κ : ℝ} (hκ : 0 < κ) {φ : Coordinates 4 → ℝ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {L : ℝ} [Fact (0 < L)] {k M : ℕ} {δ : ℝ},
      1 ≤ L → 2 ≤ k → ∀ (hδ : 0 < δ), δ ≤ 1 →
      ∀ (root : Fin k × Bool) (ord : Fin (k*2-1) ≃ OtherEndpoint root)
        (W : WhiteNoiseLaw (volume : Measure (PAMTorus L)) P)
        {R : ℝ} (hφM : Measurable (torusRealMollifier L φ)) (hR : ∀ a, |torusRealMollifier L φ a| ≤ R)
        (ξ : PAMTorus L → Ω → ℝ), Measurable (Function.uncurry ξ) →
        (∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hR a)) →
      ∀ (A : Ω → C(PAMTorus L, ℂ)), (∀ᵐ ω ∂P, ∀ a, A ω a = (ξ a ω : ℂ)) →
      ∀ (u : Fin k → ℂ) (hu : ∀ v, ‖u v‖ = 1) (hku : ∀ v, κ ≤ (u v).re), ∀ (m g : Fin k → ℂ) (Q : Fin k → ℂ[X]),
        (∀ v, 0 ≤ (m v*u v).re) → (∀ v, VanishesBelow 2 (Q v)) →
      ∀ {h q : ℝ}, 0 ≤ h → 0 ≤ q → (∀ v, ‖g v‖^2 ≤ h) →
        (∀ v, uvTruncatedCoefficientL1 M (Q v) ≤ q) →
        (∑ r ∈ (wilsonRetainedSlotDegrees (Fin k) M).filter
          (fun r ↦ includeLeading = true ∨ 2*(k-1) < wilsonSlotTotalDegree M r), endpointAnchoredNorm 1 p
          (uvSectorArityWhiteEndpointCumulant (P := P) u m hu (fun v ↦ hκ.trans_le (hku v)) hδ
            (fun v => monomial 1 (g v)) Q (fun _ => M) (fun v => (r v:ℕ)) A)) ≤
          ENNReal.ofReal (∑ a ∈ uvRetainedConnectedCounts M k,
            if includeLeading = true ∨ k-1 < a.1 + a.2 then uvDiagramMajorant C h q k a.1 a.2 else 0) := by
  obtain ⟨B₀,hTerms⟩ := uvAritySectorDiagramIntegral4_weighted_le p hκ hφ hc
  let B := max (B₀ : ℝ) 1
  have hB : 1 ≤ B := le_max_right _ _
  refine ⟨4*B^2,by nlinarith,?_⟩
  intro L hL₀ k M δ hL hk hδ hδ₁ root ord W R hφM hR ξ hξ hVer A hA u hu hku m g Q hm hQ h q hh hq hg hqM
  let T := PAMTorus L
  let Z := Fin (k*2-1) → T
  let G (v : Fin k) := monomial 1 (g v)
  have hG (v : Fin k) : VanishesBelow 1 (G v) := fun j hj => coeff_monomial_of_ne _ (Nat.ne_of_gt hj)
  have huRe (v : Fin k) : 0 < (u v).re := hκ.trans_le (hku v)
  let F (r : Fin k → Fin (M+1)) := uvSectorArityWhiteEndpointCumulant (P := P) u m hu huRe hδ G Q
    (fun _ => M) (fun v => (r v : ℕ)) A
  have hS (r : Fin k → Fin (M+1)) (a : T) (z : Fin k × Bool → T) : F r (fun e => a+z e) = F r z :=
    uvSectorArityWhiteEndpointCumulant_stationary hL W hφ hc hφM hR ξ hξ hVer A hA u m hu huRe hδ hG hQ
      (fun _ => M) (fun v => (r v : ℕ)) root.1 a z
  have hFC (r : Fin k → Fin (M+1)) : Continuous (F r) :=
    uvSectorArityWhiteEndpointCumulant_continuous hL W hφ hc hφM hR ξ hξ hVer A hA u m hu huRe hδ hG hQ
      (fun _ => M) (fun v => (r v : ℕ)) root.1
  let w := uvExteriorWeight p (n := k*2-1) (L := L)
  have hw : Continuous w := uvExteriorWeight_continuous p L
  have hw₀ (z : Z) : 0 ≤ w z := zero_le_one.trans (uvExteriorWeight_one_le p z)
  let N (r : Fin k → Fin (M+1)) := uvWeightedL1 volume w (orderedAnchoredProfile (F r) root ord)
  have hN (r : Fin k → Fin (M+1)) : 0 ≤ N r := integral_nonneg fun z => mul_nonneg (hw₀ z) (norm_nonneg _)
  have hEq (r : Fin k → Fin (M+1)) : endpointAnchoredNorm 1 p (F r) = ENNReal.ofReal (N r) := by
    rw [endpointAnchoredNorm_eq_uvWeightedL1_of_continuous zero_lt_one p (F r) (hFC r).measurable (hFC r) (hS r) root ord,
      uvScaledExteriorWeight_one]
  let A₀ := Fin k → UVWordIndex M
  let ℓ (a : A₀) (v : Fin k) : ℕ := (a v).1
  let S (a : A₀) : Finset (List (UVChainInsertion (ℓ a) × UVChainInsertion (ℓ a))) :=
    letI := uvInsertionOrder (ℓ a)
    (diagramWickMatchingLists (uvOrderedFamilyGaussianPositions (ℓ a) (fun v => (a v).2))).filter
      (fun s => ∀ v, UVReach (diagramWickProjectedEdges Sigma.fst s) root.1 v)
  have hEdges (ℓ : Fin k → ℕ) (s : List (UVChainInsertion ℓ × UVChainInsertion ℓ)) :
      @diagramWickProjectedEdges (UVChainInsertion ℓ) (Fin k) (Classical.decEq _) Sigma.fst s =
      @diagramWickProjectedEdges (UVChainInsertion ℓ) (Fin k) (instDecidableEqFin k) Sigma.fst s := by
    ext e
    simp only [diagramWickProjectedEdges,List.mem_toFinset]
  let H (ℓ : Fin k → ℕ) (s : List (UVChainInsertion ℓ × UVChainInsertion ℓ)) (ζ : Z) :=
    ∫ a, uvAritySectorDiagramAmplitude4 u m δ (fun v => uvArityEndpointAt root ord ζ (v,false))
      (fun v => uvArityEndpointAt root ord ζ (v,true)) φ ℓ s a
  let D (ℓ : Fin k → ℕ) (s : List (UVChainInsertion ℓ × UVChainInsertion ℓ)) := uvWeightedL1 volume w (H ℓ s)
  have hD₀ (ℓ : Fin k → ℕ) (s : List (UVChainInsertion ℓ × UVChainInsertion ℓ)) : 0 ≤ D ℓ s :=
    integral_nonneg fun z => mul_nonneg (hw₀ z) (norm_nonneg _)
  have hEnd : Continuous (fun ζ : Z => uvArityEndpointAt root ord ζ) := by
    apply continuous_pi
    intro e
    by_cases he : e = root
    · simpa only [uvArityEndpointAt, dif_pos he] using (continuous_const : Continuous (fun _ : Z => (0:T)))
    · simpa only [uvArityEndpointAt, dif_neg he] using (continuous_apply (ord.symm ⟨e,he⟩) : Continuous (fun ζ : Z => ζ _))
  have hSigned (a : A₀) (s : List (UVChainInsertion (ℓ a) × UVChainInsertion (ℓ a))) (hs : s ∈ S a) :
      Integrable (H (ℓ a) s) ∧ Integrable (fun ζ => w ζ * ‖H (ℓ a) s ζ‖) ∧
        uvWeightedL1 volume w (H (ℓ a) s) ≤ D (ℓ a) s := by
    letI := uvInsertionOrder (ℓ a)
    have hHC : Continuous (H (ℓ a) s) :=
      (uvAritySectorDiagramIntegral4_continuous hL u m hu huRe hδ hφ hc (ℓ a) s).comp hEnd
    have hInt : Integrable (fun ζ => w ζ * ‖H (ℓ a) s ζ‖) := (hw.mul hHC.norm).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
    exact ⟨hHC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),hInt,le_rfl⟩
  have hDterm (ℓ : Fin k → ℕ) (w₀ : ∀ v, Fin (ℓ v+1) → Bool)
      (s : List (UVChainInsertion ℓ × UVChainInsertion ℓ)) :
      letI := uvInsertionOrder ℓ
      s ∈ diagramWickMatchingLists (uvOrderedFamilyGaussianPositions ℓ w₀) →
      (∀ v, UVReach (diagramWickProjectedEdges Sigma.fst s) root.1 v) →
      D ℓ s ≤ B^(Fintype.card (UVChainInsertion ℓ)+Fintype.card (Fin k)+s.length) := by
    letI := uvInsertionOrder ℓ
    intro hs hConn
    have hHC : Continuous (H ℓ s) := (uvAritySectorDiagramIntegral4_continuous hL u m hu huRe hδ hφ hc ℓ s).comp hEnd
    have hInt : Integrable (fun ζ => w ζ * ‖H ℓ s ζ‖) := (hw.mul hHC.norm).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
    have hD : ENNReal.ofReal (D ℓ s) = ∫⁻ ζ : Z, ENNReal.ofReal (w ζ) * ‖H ℓ s ζ‖ₑ := by
      unfold D uvWeightedL1
      rw [ofReal_integral_eq_lintegral_ofReal hInt (.of_forall fun ζ ↦ mul_nonneg (hw₀ ζ) (norm_nonneg _))]
      apply lintegral_congr
      intro ζ
      rw [ENNReal.ofReal_mul (hw₀ ζ),ofReal_norm_eq_enorm]
    have hU := hTerms hL hδ hδ₁ u m hu hku hm root ord ℓ w₀ s hs
      (fun v ↦ (hEdges ℓ s).symm ▸ hConn v)
    rw [← hD] at hU
    have hR := ENNReal.toReal_le_coe_of_le_coe hU
    rw [ENNReal.toReal_ofReal (hD₀ _ _),NNReal.coe_pow] at hR
    exact hR.trans (pow_le_pow_left₀ B₀.coe_nonneg (le_max_left _ _) _)
  let K (a : A₀) (ζ : Z) := ∑ s ∈ S a, (1:ℂ) * H (ℓ a) s ζ
  have hK (a : A₀) : Integrable (K a) ∧ Integrable (fun ζ => w ζ * ‖K a ζ‖) ∧
      uvWeightedL1 volume w (K a) ≤ ∑ s ∈ S a, D (ℓ a) s := by
    have h := uvWeightedL1_sum_mul_le (S a) w hw.measurable hw₀ (fun _ => 1) (H (ℓ a))
      (fun s hs => (hSigned a s hs).1) (fun s hs => (hSigned a s hs).2.1)
    refine ⟨h.1,h.2.1,h.2.2.trans ?_⟩
    simp only [norm_one,one_mul]
    exact sum_le_sum fun s hs => (hSigned a s hs).2.2
  let c (r : Fin k → Fin (M+1)) (a : A₀) := ∏ v, uvArityWordCoefficient (G v) (Q v) (r v) (a v)
  have hExpand (r : Fin k → Fin (M+1)) (ζ : Z) : orderedAnchoredProfile (F r) root ord ζ =
      ∑ a : A₀, c r a * K a ζ := by
    let e := uvArityEndpointAt root ord ζ
    have hFill : fillEndpoint root (0:T) (fun j => ζ (ord.symm j)) = e := by
      funext j
      by_cases hj : j = root <;> simp only [fillEndpoint,e,uvArityEndpointAt,hj,dif_pos,dif_neg]
    change F r (fillEndpoint root (0:T) (fun j => ζ (ord.symm j))) = _
    rw [hFill]
    change uvOrderedCumulant P _ = _
    rw [uvSectorAritySmoothedCoefficient_cumulant_connected hL W hφ hc hφM hR ξ hξ hVer A hA u m hu huRe hδ
      (fun v => e (v,false)) (fun v => e (v,true)) (fun v => uvArityRightHeatProfile4 hδ (e (v,true)))
      (fun _ _ => rfl) hG hQ (fun _ => M) (fun v => (r v:ℕ)) root.1]
    apply sum_congr (by ext; simp)
    intro a _
    congr 1
    rw [uvSectorArityConnectedPhysicalWord4_eq_sum_integrals hL u m hu huRe hδ
      (fun v => e (v,false)) (fun v => e (v,true)) hφ hc root.1 (ℓ a) (fun v => (a v).2) (uvInsertionOrder (ℓ a))]
    simp only [K,one_mul]
    refine sum_congr ?_ (fun _ _ => rfl)
    ext s
    simp only [S,mem_filter,hEdges]
  have hRate (r : Fin k → Fin (M+1)) : N r ≤ ∑ a : A₀, ∑ s ∈ S a, ‖c r a‖*D (ℓ a) s := by
    have h := uvWeightedL1_sum_mul_le (univ : Finset A₀) w hw.measurable hw₀ (c r) K
      (fun a _ => (hK a).1) (fun a _ => (hK a).2.1)
    change uvWeightedL1 volume w (orderedAnchoredProfile (F r) root ord) ≤ _
    rw [funext (hExpand r)]
    apply h.2.2.trans
    apply sum_le_sum
    intro a _
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hK a).2.2 (norm_nonneg _)
  let select (j d : ℕ) := includeLeading = true ∨ k-1 < j+d
  let U₀ := wilsonRetainedSlotDegrees (Fin k) M
  let U₁ := U₀.filter (fun r ↦ includeLeading = true ∨ 2*(k-1) < wilsonSlotTotalDegree M r)
  let D₁ (ℓ : Fin k → ℕ) (s : List (UVChainInsertion ℓ × UVChainInsertion ℓ)) :=
    if select s.length (Fintype.card (UVChainInsertion ℓ)-2*s.length) then D ℓ s else 0
  have hD₁₀ (ℓ : Fin k → ℕ) (s : List (UVChainInsertion ℓ × UVChainInsertion ℓ)) : 0 ≤ D₁ ℓ s := by
    unfold D₁
    split_ifs
    · exact hD₀ _ _
    · exact le_rfl
  have hTerm (r : Fin k → Fin (M+1)) (hr : r ∈ U₁) (a : A₀)
      (s : List (UVChainInsertion (ℓ a) × UVChainInsertion (ℓ a))) (hs : s ∈ S a) :
      ‖c r a‖*D (ℓ a) s = ‖c r a‖*D₁ (ℓ a) s := by
    letI := uvInsertionOrder (ℓ a)
    unfold D₁
    split_ifs with hs₀
    · rfl
    · have hJ := diagramConnectedWickMatching_minimum root.1 Sigma.fst (mem_filter.mp hs).1 (mem_filter.mp hs).2
      rw [Fintype.card_fin, ← diagramWickMatchingLists_length (mem_filter.mp hs).1] at hJ
      have hBare : Fintype.card (UVChainInsertion (ℓ a)) - 2*s.length = 0 := by
        have hK := (not_or.mp hs₀).2
        omega
      have hDegree : (∑ v, (r v : ℕ)) ≠ 2*s.length := by
        have hK := (not_or.mp hs₀).2
        have hLead := (mem_filter.mp hr).2.resolve_left (not_or.mp hs₀).1
        unfold wilsonSlotTotalDegree at hLead
        omega
      have hZero : c r a = 0 := uvAritySlotCoefficient_zero_of_noBare_degree M g Q a r s
        (mem_filter.mp hs).1 hBare hDegree
      simp only [hZero,norm_zero,zero_mul]
  have hPhysical : (∑ r ∈ U₁, N r) ≤ uvAbsoluteSlotShapeSum4 M k root.1 g Q D₁ := by
    calc
      _ ≤ ∑ r ∈ U₁, ∑ a : A₀, ∑ s ∈ S a, ‖c r a‖*D₁ (ℓ a) s := by
        apply sum_le_sum
        intro r hr
        exact (hRate r).trans_eq (sum_congr rfl fun a _ ↦ sum_congr rfl fun s hs ↦ hTerm r hr a s hs)
      _ ≤ ∑ r ∈ U₀, ∑ a : A₀, ∑ s ∈ S a, ‖c r a‖*D₁ (ℓ a) s :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun r _ _ ↦
          sum_nonneg fun a _ ↦ sum_nonneg fun s _ ↦ mul_nonneg (norm_nonneg _) (hD₁₀ _ _)
      _ = _ := rfl
  have hBound := uvAbsoluteSlotShapeSum4_classBound M k root.1 hk hB hh hq g Q hg hqM D₁ hD₁₀
    (fun ℓ w s hs => by
      unfold D₁
      split_ifs
      · have hb := hDterm ℓ w s
          (mem_filter.mp hs).1 (fun v => (hEdges ℓ s).symm ▸ (mem_filter.mp hs).2 v)
        simpa only [Fintype.card_fin] using hb
      · positivity) select (fun ℓ s hSkip ↦ if_neg hSkip)
  change (∑ r ∈ U₁, endpointAnchoredNorm 1 p (F r)) ≤ _
  simp_rw [hEq, ← ENNReal.ofReal_sum_of_nonneg (fun r _ => hN r)]
  exact ENNReal.ofReal_le_ofReal (hPhysical.trans hBound)

/-- The ultraviolet factorial bound with the complete retained density. -/
theorem uvArityIndependentSectorAbsoluteWhiteEndpoints4_weighted_bound (p : ℕ) {κ : ℝ} (hκ : 0 < κ) {φ : Coordinates 4 → ℝ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {L : ℝ} [Fact (0 < L)] {k M : ℕ} {δ : ℝ},
      1 ≤ L → 2 ≤ k → ∀ (hδ : 0 < δ), δ ≤ 1 →
      ∀ (root : Fin k × Bool) (ord : Fin (k*2-1) ≃ OtherEndpoint root)
        (W : WhiteNoiseLaw (volume : Measure (PAMTorus L)) P)
        {R : ℝ} (hφM : Measurable (torusRealMollifier L φ)) (hR : ∀ a, |torusRealMollifier L φ a| ≤ R)
        (ξ : PAMTorus L → Ω → ℝ), Measurable (Function.uncurry ξ) →
        (∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hR a)) →
      ∀ (A : Ω → C(PAMTorus L, ℂ)), (∀ᵐ ω ∂P, ∀ a, A ω a = (ξ a ω : ℂ)) →
      ∀ (u : Fin k → ℂ) (hu : ∀ v, ‖u v‖ = 1) (hku : ∀ v, κ ≤ (u v).re), ∀ (m g : Fin k → ℂ) (Q : Fin k → ℂ[X]),
        (∀ v, 0 ≤ (m v*u v).re) → (∀ v, VanishesBelow 2 (Q v)) →
      ∀ {h q : ℝ}, 0 ≤ h → 0 ≤ q → (∀ v, ‖g v‖^2 ≤ h) →
        (∀ v, uvTruncatedCoefficientL1 M (Q v) ≤ q) →
        C^2*((M:ℝ)+1)*h ≤ 1/2 → C*q ≤ 1/2 →
        (∑ r ∈ wilsonRetainedSlotDegrees (Fin k) M, endpointAnchoredNorm 1 p
          (uvSectorArityWhiteEndpointCumulant (P := P) u m hu (fun v ↦ hκ.trans_le (hku v)) hδ
            (fun v => monomial 1 (g v)) Q (fun _ => M) (fun v => (r v:ℕ)) A)) ≤
          ENNReal.ofReal ((8*C^4)^k*(k.factorial:ℝ)*h^(k-1)) := by
  obtain ⟨C,hC,hClass⟩ := uvArityIndependentSectorAbsoluteWhiteEndpoints4_weighted_classBound (P := P) p true hκ hφ hc
  refine ⟨C,hC,?_⟩
  intro L hL₀ k M δ hL hk hδ hδ₁ root ord W R hφM hR ξ hξ hVer A hA u hu hku m g Q hm hQ h q hh hq hg hqM hSmall hBare
  have h := hClass hL hk hδ hδ₁ root ord W hφM hR ξ hξ hVer A hA u hu hku m g Q hm hQ hh hq hg hqM
  simp only [true_or, if_true] at h
  rw [filter_true_of_mem (fun _ _ => trivial)] at h
  exact h.trans (ENNReal.ofReal_le_ofReal (uvRetainedConnectedCounts_majorant hC hh hq hk hSmall hBare))

/-- Bound the actual ultraviolet density in its absolute slot norm,
with the option to omit the lowest connected degree and Wick class. -/
theorem uvAritySectorAbsoluteWhiteEndpoints4_weighted_classBound (p : ℕ) (includeLeading : Bool) {κ : ℝ} (hκ : 0 < κ) {φ : Coordinates 4 → ℝ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {L : ℝ} [Fact (0 < L)] {k M : ℕ} {δ : ℝ},
      1 ≤ L → 2 ≤ k → ∀ (hδ : 0 < δ), δ ≤ 1 →
      ∀ (root : Fin k × Bool) (ord : Fin (k*2-1) ≃ OtherEndpoint root)
        (W : WhiteNoiseLaw (volume : Measure (PAMTorus L)) P)
        {R : ℝ} (hφM : Measurable (torusRealMollifier L φ)) (hR : ∀ a, |torusRealMollifier L φ a| ≤ R)
        (ξ : PAMTorus L → Ω → ℝ), Measurable (Function.uncurry ξ) →
        (∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hR a)) →
      ∀ (A : Ω → C(PAMTorus L, ℂ)), (∀ᵐ ω ∂P, ∀ a, A ω a = (ξ a ω : ℂ)) →
      ∀ {u : ℂ} (hu : ‖u‖ = 1) (hku : κ ≤ u.re), ∀ (m g : Fin k → ℂ) (Q : Fin k → ℂ[X]),
        (∀ v, 0 ≤ (m v*u).re) → (∀ v, VanishesBelow 2 (Q v)) →
      ∀ {h q : ℝ}, 0 ≤ h → 0 ≤ q → (∀ v, ‖g v‖^2 ≤ h) →
        (∀ v, uvTruncatedCoefficientL1 M (Q v) ≤ q) →
        (∑ r ∈ (wilsonRetainedSlotDegrees (Fin k) M).filter
          (fun r ↦ includeLeading = true ∨ 2*(k-1) < wilsonSlotTotalDegree M r), endpointAnchoredNorm 1 p
          (uvArityWhiteEndpointCumulant (P := P) hu (hκ.trans_le hku) m hδ
            (fun v => monomial 1 (g v)) Q (fun _ => M) (fun v => (r v:ℕ)) A)) ≤
          ENNReal.ofReal (∑ a ∈ uvRetainedConnectedCounts M k,
            if includeLeading = true ∨ k-1 < a.1 + a.2 then uvDiagramMajorant C h q k a.1 a.2 else 0) := by
  obtain ⟨C,hC,hBound⟩ := uvArityIndependentSectorAbsoluteWhiteEndpoints4_weighted_classBound
    (P := P) p includeLeading hκ hφ hc
  refine ⟨C,hC,?_⟩
  intro L hL₀ k M δ hL hk hδ hδ₁ root ord W R hφM hR ξ hξ hVer A hA u hu hku m g Q hm hQ h q hh hq hg hqM
  exact hBound hL hk hδ hδ₁ root ord W hφM hR ξ hξ hVer A hA (fun _ ↦ u)
    (fun _ ↦ hu) (fun _ ↦ hku) m g Q hm hQ hh hq hg hqM

/-- The ultraviolet factorial bound with the complete retained density. -/
theorem uvAritySectorAbsoluteWhiteEndpoints4_weighted_bound (p : ℕ) {κ : ℝ} (hκ : 0 < κ) {φ : Coordinates 4 → ℝ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {L : ℝ} [Fact (0 < L)] {k M : ℕ} {δ : ℝ},
      1 ≤ L → 2 ≤ k → ∀ (hδ : 0 < δ), δ ≤ 1 →
      ∀ (root : Fin k × Bool) (ord : Fin (k*2-1) ≃ OtherEndpoint root)
        (W : WhiteNoiseLaw (volume : Measure (PAMTorus L)) P)
        {R : ℝ} (hφM : Measurable (torusRealMollifier L φ)) (hR : ∀ a, |torusRealMollifier L φ a| ≤ R)
        (ξ : PAMTorus L → Ω → ℝ), Measurable (Function.uncurry ξ) →
        (∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hR a)) →
      ∀ (A : Ω → C(PAMTorus L, ℂ)), (∀ᵐ ω ∂P, ∀ a, A ω a = (ξ a ω : ℂ)) →
      ∀ {u : ℂ} (hu : ‖u‖ = 1) (hku : κ ≤ u.re), ∀ (m g : Fin k → ℂ) (Q : Fin k → ℂ[X]),
        (∀ v, 0 ≤ (m v*u).re) → (∀ v, VanishesBelow 2 (Q v)) →
      ∀ {h q : ℝ}, 0 ≤ h → 0 ≤ q → (∀ v, ‖g v‖^2 ≤ h) →
        (∀ v, uvTruncatedCoefficientL1 M (Q v) ≤ q) →
        C^2*((M:ℝ)+1)*h ≤ 1/2 → C*q ≤ 1/2 →
        (∑ r ∈ wilsonRetainedSlotDegrees (Fin k) M, endpointAnchoredNorm 1 p
          (uvArityWhiteEndpointCumulant (P := P) hu (hκ.trans_le hku) m hδ
            (fun v => monomial 1 (g v)) Q (fun _ => M) (fun v => (r v:ℕ)) A)) ≤
          ENNReal.ofReal ((8*C^4)^k*(k.factorial:ℝ)*h^(k-1)) := by
  obtain ⟨C,hC,hBound⟩ := uvArityIndependentSectorAbsoluteWhiteEndpoints4_weighted_bound (P := P) p hκ hφ hc
  refine ⟨C,hC,?_⟩
  intro L hL₀ k M δ hL hk hδ hδ₁ root ord W R hφM hR ξ hξ hVer A hA u hu hku m g Q hm hQ h q hh hq hg hqM hSmall hBare
  exact hBound hL hk hδ hδ₁ root ord W hφM hR ξ hξ hVer A hA (fun _ ↦ u)
    (fun _ ↦ hu) (fun _ ↦ hku) m g Q hm hQ hh hq hg hqM hSmall hBare

end PAM4D
