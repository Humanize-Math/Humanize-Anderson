import PAM4D.WilsonUVEntryDilation
import PAM4D.UVNoiseDilation
import PAM4D.UVAbsoluteEntry

/-!
# Physical ultraviolet entry bounds on the real Wilson path
-/

open Function MeasureTheory Polynomial Finset
open scoped BigOperators Classical ContinuousMap Polynomial ENNReal

noncomputable section
namespace PAM4D

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

set_option maxHeartbeats 1500000 in
theorem wilsonLogArityCap_actual_uv_real_classBound (p : ℕ) (includeLeading : Bool) {φ : Coordinates 4 → ℝ}
    (hφ : Continuous φ) (hcφ : HasCompactSupport φ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {V : Type} [Fintype V] [Nonempty V] {L ε ρ γ δ : ℝ}
      [Fact (0 < L)] [Fact (0 < L/ε)] (hL : 1 ≤ L) (hε : 0 < ε) (hε₁ : ε ≤ 1) (hερ : ε ≤ ρ)
      (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (W : WhiteNoiseLaw (volume : Measure (PAMTorus L)) P)
      (hφε : Continuous (uvDilationRealMollifier ε φ)) (hcφε : HasCompactSupport (uvDilationRealMollifier ε φ))
      {B B' : ℝ} (hM : Measurable (torusRealMollifier L (uvDilationRealMollifier ε φ)))
      (hB : ∀ a, |torusRealMollifier L (uvDilationRealMollifier ε φ) a| ≤ B)
      (hM' : Measurable (torusRealMollifier (L/ε) φ))
      (hB' : ∀ a, |torusRealMollifier (L/ε) φ a| ≤ B')
      (ξ : PAMTorus L → Ω → ℝ) (hξ : Measurable (uncurry ξ))
      (hVer : ∀ x, ξ x =ᵐ[P] W.evaluate (mollifierNoiseTest hM hB x))
      (A : Ω → C(PAMTorus L,ℂ)) (hA : ∀ᵐ ω ∂P, ∀ x, A ω x = (ξ x ω : ℂ))
      (M k : ℕ) (hk : 2 ≤ k) (m g : V → ℂ) (Q : V → ℂ[X])
      (hm : ∀ j, 0 ≤ (m j).re) (hQ : ∀ j, VanishesBelow 2 (Q j))
      {h q : ℝ}, 0 ≤ h → 0 ≤ q → (∀ j, ‖g j‖ ^ 2 ≤ h) →
      (∀ j, uvTruncatedCoefficientL1 M (uvDilationBare ε (Q j)) ≤ q) →
      (⨆ d : Fin k → V, ∑ n ∈ (wilsonRetainedSlotDegrees (Fin k) M).filter
        (fun n ↦ includeLeading = true ∨ 2*(k-1) < wilsonSlotTotalDegree M n),
        aritySpatialScale ε k * endpointAnchoredNorm ε p
          (wilsonLogEndpointDensity (P := P) (u := 1) (by simp) (by norm_num)
            (m ∘ d) (fun i ↦ monomial 1 (g (d i))) (Q ∘ d) (fun _ ↦ M) (fun i ↦ (n i : ℕ))
            (ρ := ρ) (γ := γ) hε hδ A 0)) ≤ ENNReal.ofReal (∑ a ∈ uvRetainedConnectedCounts M k,
              if includeLeading = true ∨ k-1 < a.1 + a.2 then uvDiagramMajorant C h q k a.1 a.2 else 0) := by
  obtain ⟨C,hC,hUnit⟩ := uvArityAbsoluteWhiteEndpoints4_weighted_classBound (P := P) p includeLeading hφ hcφ
  refine ⟨C,hC,?_⟩
  intro V _ _ L ε ρ γ δ _ _ hL hε hε₁ hερ hδ hδ₁ W hφε hcφε B B' hM hB hM' hB' ξ hξ hVer A hA M k hk
    m g Q hm hQ h q hh hq hg hqM
  let e := torusUVDilation L ε
  let hu : ‖(1:ℂ)‖ = 1 := by simp
  let huRe : 0 < (1:ℂ).re := by norm_num
  let G (j : V) := monomial 1 (g j)
  have hG (j : V) : VanishesBelow 1 (G j) := fun i hi ↦ coeff_monomial_of_ne _ (Nat.ne_of_gt hi)
  let W' := uvDilationWhiteNoise hε W
  let ξ' (x : PAMTorus (L/ε)) (ω : Ω) := ε ^ 2 * ξ (e x) ω
  let A' (ω : Ω) := uvDilationSample (ε := ε) (A ω)
  have hξ' : Measurable (uncurry ξ') := measurable_const.mul
    (hξ.comp ((e.continuous.measurable.comp measurable_fst).prodMk measurable_snd))
  have hVer' (x : PAMTorus (L/ε)) : ξ' x =ᵐ[P] W'.evaluate (mollifierNoiseTest hM' hB' x) := by
    have h : ξ' x =ᵐ[P] fun ω ↦ ε ^ 2 * W.evaluate (mollifierNoiseTest hM hB (e x)) ω :=
      (hVer (e x)).mono fun _ hω ↦ congrArg (fun r : ℝ ↦ ε ^ 2 * r) hω
    exact Filter.EventuallyEq.trans h (uvDilationNoise_ae_evaluate hε W φ hM hB hM' hB' x)
  have hA' : ∀ᵐ ω ∂P, ∀ x, A' ω x = (ξ' x ω : ℂ) := hA.mono fun ω hω x ↦ by
    change (ε : ℂ) ^ 2 * A ω (e x) = (((ε ^ 2 * ξ (e x) ω) : ℝ) : ℂ)
    rw [hω]
    push_cast
    rfl
  have hL' : 1 ≤ L/ε := (le_div_iff₀ hε).mpr (by simpa using hε₁.trans hL)
  let root : Fin k := ⟨0,by omega⟩
  let root' : Fin k × Bool := (root,false)
  let eord : Fin (k*2-1) ≃ OtherEndpoint root' := Fintype.equivOfCardEq (by
    simp only [Fintype.card_fin,Fintype.card_subtype_compl,Fintype.card_prod,Fintype.card_bool,Fintype.card_subtype_eq])
  let r := wilsonLogRadius ε 0
  have hr : r = ε := by simp [r,wilsonLogRadius]
  let S := (wilsonRetainedSlotDegrees (Fin k) M).filter
    (fun n ↦ includeLeading = true ∨ 2*(k-1) < wilsonSlotTotalDegree M n)
  apply iSup_le
  intro d
  let m' (i : Fin k) := (ε:ℂ)^2 * m (d i)
  let Q' (i : Fin k) := uvDilationBare ε (Q (d i))
  have hm' (i : Fin k) : 0 ≤ (m' i).re := by
    simpa only [m', ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      using mul_nonneg (sq_nonneg ε) (hm (d i))
  have hQ' (i : Fin k) : VanishesBelow 2 (Q' i) := by
    intro j hj
    simp only [Q',uvDilationBare,Polynomial.coeff_smul,hQ _ _ hj,smul_zero]
  let X (n : Fin k → Fin (M+1)) := wilsonLogEndpointDensity (P := P) hu huRe (m ∘ d) (G ∘ d) (Q ∘ d)
    (fun _ ↦ M) (fun j ↦ (n j : ℕ)) (ρ := ρ) (γ := γ) hε hδ A 0
  let X' (n : Fin k → Fin (M+1)) := uvArityWhiteEndpointCumulant (P := P) hu huRe m' hδ (G ∘ d) Q'
    (fun _ ↦ M) (fun j ↦ (n j : ℕ)) A'
  have hPoint (n : Fin k → Fin (M+1)) : aritySpatialScale ε k * endpointAnchoredNorm ε p (X n) =
      endpointAnchoredNorm 1 p (X' n) := by
    have hXC : Continuous (X n) := (wilsonLogEndpointDensity_continuous_stationary_even hL W hφε hcφε hM hB
      ξ hξ hVer A hA hu huRe (m ∘ d) (fun i ↦ hG (d i)) (fun i ↦ hQ (d i)) (fun _ ↦ M) (fun j ↦ (n j : ℕ))
      (ρ := ρ) (γ := γ) hε hδ root 0).1
    have hX'C : Continuous (X' n) := uvArityWhiteEndpointCumulant_continuous hL' W' hφ hcφ hM' hB' ξ' hξ' hVer' A' hA'
      hu huRe m' hδ (fun i ↦ hG (d i)) hQ' (fun _ ↦ M) (fun j ↦ (n j : ℕ)) root
    exact wilsonLogEndpointDensity_entry_norm_eq hε hερ hδ hu huRe (by omega) p (m ∘ d) (G ∘ d) (Q ∘ d)
      (fun _ ↦ M) (fun j ↦ (n j : ℕ)) A (ρ := ρ) (γ := γ) hXC.measurable hX'C.measurable
  change (∑ n ∈ S, aritySpatialScale ε k * endpointAnchoredNorm ε p (X n)) ≤ _
  rw [Finset.sum_congr rfl (fun n _ ↦ hPoint n)]
  exact hUnit hL' hk hδ hδ₁ root' eord W' hM' hB' ξ' hξ' hVer' A' hA' m' (g ∘ d) Q' hm' hQ'
    hh hq (fun j ↦ hg (d j)) (fun j ↦ hqM (d j))

set_option maxHeartbeats 1500000 in
theorem wilsonLogArityCap_actual_uv_real (p : ℕ) {φ : Coordinates 4 → ℝ}
    (hφ : Continuous φ) (hcφ : HasCompactSupport φ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {V : Type} [Fintype V] [Nonempty V] {L ε ρ γ δ : ℝ}
      [Fact (0 < L)] [Fact (0 < L/ε)] (hL : 1 ≤ L) (hε : 0 < ε) (hε₁ : ε ≤ 1) (hερ : ε ≤ ρ)
      (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (W : WhiteNoiseLaw (volume : Measure (PAMTorus L)) P)
      (hφε : Continuous (uvDilationRealMollifier ε φ)) (hcφε : HasCompactSupport (uvDilationRealMollifier ε φ))
      {B B' : ℝ} (hM : Measurable (torusRealMollifier L (uvDilationRealMollifier ε φ)))
      (hB : ∀ a, |torusRealMollifier L (uvDilationRealMollifier ε φ) a| ≤ B)
      (hM' : Measurable (torusRealMollifier (L/ε) φ))
      (hB' : ∀ a, |torusRealMollifier (L/ε) φ a| ≤ B')
      (ξ : PAMTorus L → Ω → ℝ) (hξ : Measurable (uncurry ξ))
      (hVer : ∀ x, ξ x =ᵐ[P] W.evaluate (mollifierNoiseTest hM hB x))
      (A : Ω → C(PAMTorus L,ℂ)) (hA : ∀ᵐ ω ∂P, ∀ x, A ω x = (ξ x ω : ℂ))
      (M k : ℕ) (hk : 2 ≤ k) (m g : V → ℂ) (Q : V → ℂ[X])
      (hm : ∀ j, 0 ≤ (m j).re) (hQ : ∀ j, VanishesBelow 2 (Q j))
      {h q : ℝ}, 0 ≤ h → 0 ≤ q → (∀ j, ‖g j‖ ^ 2 ≤ h) →
      (∀ j, uvTruncatedCoefficientL1 M (uvDilationBare ε (Q j)) ≤ q) →
      C ^ 2 * ((M : ℝ) + 1) * h ≤ 1/2 → C * q ≤ 1/2 →
      wilsonLogArityCap (P := P) p (u := 1) (by simp) (by norm_num) m (fun j ↦ monomial 1 (g j))
        Q M (ρ := ρ) (γ := γ) hε hδ A k 0 ≤ ENNReal.ofReal ((8*C^4)^k*(k.factorial:ℝ)*h^(k-1)) := by
  obtain ⟨C,hC,hClass⟩ := wilsonLogArityCap_actual_uv_real_classBound (P := P) p true hφ hcφ
  refine ⟨C,hC,?_⟩
  intro V _ _ L ε ρ γ δ _ _ hL hε hε₁ hερ hδ hδ₁ W hφε hcφε B B' hM hB hM' hB' ξ hξ hVer A hA M k hk
    m g Q hm hQ h q hh hq hg hqM hSmall hBare
  have h := hClass (ρ := ρ) (γ := γ) hL hε hε₁ hερ hδ hδ₁ W hφε hcφε hM hB hM' hB'
    ξ hξ hVer A hA M k hk m g Q hm hQ hh hq hg hqM
  simp only [true_or, if_true] at h
  simp_rw [Finset.filter_true_of_mem (fun _ _ => trivial)] at h
  unfold wilsonLogArityCap wilsonFiniteArityNorm
  apply iSup_le
  intro d
  have hr : wilsonLogRadius ε 0 = ε := by simp [wilsonLogRadius]
  rw [hr]
  change (∑ n ∈ wilsonRetainedSlotDegrees (Fin k) M,
    aritySpatialScale ε (Fintype.card (Fin k)) * endpointAnchoredNorm ε p
      (wilsonLogEndpointDensity (P := P) (u := 1) (by simp) (by norm_num)
        (m ∘ d) (fun i ↦ monomial 1 (g (d i))) (Q ∘ d) (fun _ ↦ M) (fun i ↦ (n i : ℕ))
        (ρ := ρ) (γ := γ) hε hδ A 0)) ≤ _
  rw [Fintype.card_fin]
  exact (le_iSup _ d).trans (h.trans
    (ENNReal.ofReal_le_ofReal (uvRetainedConnectedCounts_majorant hC hh hq hk hSmall hBare)))

end PAM4D
