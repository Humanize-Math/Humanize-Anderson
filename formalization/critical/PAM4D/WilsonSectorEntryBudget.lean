import PAM4D.WilsonSectorEntryDilation
import PAM4D.UVNoiseDilation
import PAM4D.UVSectorAbsoluteEntry

/-!
# Physical ultraviolet budgets for independently angled Wilson trajectories
-/

open Function MeasureTheory Finset Polynomial
open scoped BigOperators Classical ContinuousMap Polynomial ENNReal

noncomputable section
namespace PAM4D

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

set_option maxHeartbeats 1300000 in
theorem wilsonSectorEntryBudget_classBound (p : ℕ) (includeLeading : Bool) {κ : ℝ} (hκ : 0 < κ)
    {φ : Coordinates 4 → ℝ} (hφ : Continuous φ) (hcφ : HasCompactSupport φ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {V : Type} [Fintype V] {L ε δ : ℝ} [Fact (0 < L)] [Fact (0 < L/ε)],
      1 ≤ L → ∀ (hε : 0 < ε), ε ≤ 1 → ∀ (hδ : 0 < δ), δ ≤ 1 →
      ∀ (W : WhiteNoiseLaw (volume : Measure (PAMTorus L)) P)
        {B B' : ℝ} (hM : Measurable (torusRealMollifier L (uvDilationRealMollifier ε φ)))
        (hB : ∀ a, |torusRealMollifier L (uvDilationRealMollifier ε φ) a| ≤ B)
        (hM' : Measurable (torusRealMollifier (L/ε) φ))
        (hB' : ∀ a, |torusRealMollifier (L/ε) φ a| ≤ B')
        (ξ : PAMTorus L → Ω → ℝ), Measurable (uncurry ξ) →
        (∀ x, ξ x =ᵐ[P] W.evaluate (mollifierNoiseTest hM hB x)) →
      ∀ (A : Ω → C(PAMTorus L,ℂ)), (∀ᵐ ω ∂P, ∀ x, A ω x = (ξ x ω : ℂ)) →
      ∀ (M k : ℕ), 2 ≤ k →
      ∀ (u m g : V → ℂ) (Q : V → ℂ[X]) (hu : ∀ i, ‖u i‖ = 1) (hku : ∀ i, κ ≤ (u i).re),
        (∀ i, 0 ≤ (m i*u i).re) → (∀ i, VanishesBelow 2 (Q i)) →
      ∀ {h q : ℝ}, 0 ≤ h → 0 ≤ q → (∀ i, ‖g i‖^2 ≤ h) →
        (∀ i, uvTruncatedCoefficientL1 M (uvDilationBare ε (Q i)) ≤ q) →
      (⨆ d : Fin k → V, ∑ n ∈ (wilsonRetainedSlotDegrees (Fin k) M).filter
          (fun n ↦ includeLeading = true ∨ 2*(k-1) < wilsonSlotTotalDegree M n),
          aritySpatialScale ε k * endpointAnchoredNorm ε p
            (wilsonSectorEntryEndpointDensity (P := P) hε hδ (u ∘ d) (m ∘ d)
              (fun i ↦ hu (d i)) (fun i ↦ hκ.trans_le (hku (d i))) (fun i ↦ monomial 1 (g (d i)))
              (Q ∘ d) (fun _ ↦ M) (fun i ↦ (n i : ℕ)) A)) ≤
        ENNReal.ofReal (∑ a ∈ uvRetainedConnectedCounts M k,
          if includeLeading = true ∨ k-1 < a.1 + a.2 then uvDiagramMajorant C h q k a.1 a.2 else 0) := by
  obtain ⟨C,hC,hUnit⟩ :=
    uvArityIndependentSectorAbsoluteWhiteEndpoints4_weighted_classBound (P := P) p includeLeading hκ hφ hcφ
  refine ⟨C,hC,?_⟩
  intro V hV L ε δ hL₀ hL'₀ hL hε hε₁ hδ hδ₁ W B B' hM hB hM' hB' ξ hξ hVer A hA M k hk
    u m g Q hu hku hm hQ h q hh hq hg hqM
  let e := torusUVDilation L ε
  let W' := uvDilationWhiteNoise hε W
  let ξ' (x : PAMTorus (L/ε)) (ω : Ω) := ε^2 * ξ (e x) ω
  let A' (ω : Ω) := uvDilationSample (ε := ε) (A ω)
  have hξ' : Measurable (uncurry ξ') := measurable_const.mul
    (hξ.comp ((e.continuous.measurable.comp measurable_fst).prodMk measurable_snd))
  have hVer' (x : PAMTorus (L/ε)) : ξ' x =ᵐ[P] W'.evaluate (mollifierNoiseTest hM' hB' x) := by
    have h : ξ' x =ᵐ[P] fun ω ↦ ε^2 * W.evaluate (mollifierNoiseTest hM hB (e x)) ω :=
      (hVer (e x)).mono fun _ hω ↦ congrArg (fun r : ℝ ↦ ε^2*r) hω
    exact h.trans (uvDilationNoise_ae_evaluate hε W φ hM hB hM' hB' x)
  have hA' : ∀ᵐ ω ∂P, ∀ x, A' ω x = (ξ' x ω : ℂ) := hA.mono fun ω hω x ↦ by
    change (ε:ℂ)^2 * A ω (e x) = (((ε^2 * ξ (e x) ω):ℝ):ℂ)
    rw [hω]
    push_cast
    rfl
  have hL' : 1 ≤ L/ε := (le_div_iff₀ hε).mpr (by simpa only [one_mul] using hε₁.trans hL)
  let root : Fin k := ⟨0,by omega⟩
  let root' : Fin k × Bool := (root,false)
  let ord : Fin (k*2-1) ≃ OtherEndpoint root' := Fintype.equivOfCardEq (by
    simp only [Fintype.card_fin,Fintype.card_subtype_compl,Fintype.card_prod,Fintype.card_bool,Fintype.card_subtype_eq])
  let S := (wilsonRetainedSlotDegrees (Fin k) M).filter
    (fun n ↦ includeLeading = true ∨ 2*(k-1) < wilsonSlotTotalDegree M n)
  apply iSup_le
  intro d
  let u' : Fin k → ℂ := u ∘ d
  let m' (i : Fin k) := (ε:ℂ)^2 * m (d i)
  let G (i : Fin k) := monomial 1 (g (d i))
  let Q' (i : Fin k) := uvDilationBare ε (Q (d i))
  have hu' (i : Fin k) : ‖u' i‖ = 1 := hu (d i)
  have hku' (i : Fin k) : κ ≤ (u' i).re := hku (d i)
  have huRe (i : Fin k) : 0 < (u' i).re := hκ.trans_le (hku' i)
  have hm' (i : Fin k) : 0 ≤ (m' i*u' i).re := by
    change 0 ≤ (((ε:ℂ)^2 * m (d i))*u (d i)).re
    rw [mul_assoc, ← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact mul_nonneg (sq_nonneg ε) (hm (d i))
  have hG (i : Fin k) : VanishesBelow 1 (G i) := fun j hj ↦ coeff_monomial_of_ne _ (Nat.ne_of_gt hj)
  have hQ' (i : Fin k) : VanishesBelow 2 (Q' i) := by
    intro j hj
    simp only [Q',uvDilationBare,Polynomial.coeff_smul,hQ _ _ hj,smul_zero]
  let X (n : Fin k → Fin (M+1)) := wilsonSectorEntryEndpointDensity (P := P) hε hδ
    u' (m ∘ d) hu' huRe G (Q ∘ d) (fun _ ↦ M) (fun j ↦ (n j : ℕ)) A
  let X' (n : Fin k → Fin (M+1)) := uvSectorArityWhiteEndpointCumulant (P := P)
    u' m' hu' huRe hδ G Q' (fun _ ↦ M) (fun j ↦ (n j : ℕ)) A'
  have hPoint (n : Fin k → Fin (M+1)) : aritySpatialScale ε k * endpointAnchoredNorm ε p (X n) =
      endpointAnchoredNorm 1 p (X' n) := by
    have hX'C : Continuous (X' n) := uvSectorArityWhiteEndpointCumulant_continuous hL' W' hφ hcφ hM' hB'
      ξ' hξ' hVer' A' hA' u' m' hu' huRe hδ hG hQ' (fun _ ↦ M) (fun j ↦ (n j : ℕ)) root
    exact wilsonSectorEntryEndpointDensity_norm_eq hε hδ (by omega) p u' (m ∘ d) hu' huRe
      G (Q ∘ d) (fun _ ↦ M) (fun j ↦ (n j : ℕ)) A hX'C.measurable
  change (∑ n ∈ S, aritySpatialScale ε k * endpointAnchoredNorm ε p (X n)) ≤ _
  rw [Finset.sum_congr rfl fun n _ ↦ hPoint n]
  exact hUnit hL' hk hδ hδ₁ root' ord W' hM' hB' ξ' hξ' hVer' A' hA'
    u' hu' hku' m' (g ∘ d) Q' hm' hQ' hh hq (fun j ↦ hg (d j)) (fun j ↦ hqM (d j))

end PAM4D
