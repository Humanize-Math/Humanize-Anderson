import PAM4D.EndpointProfileNorm
import PAM4D.UVEndpointContinuity
import PAM4D.UVRetainedEntryIdentification
import PAM4D.NoiseSampleMoments

/-!
# Complete weighted ultraviolet entry estimate
-/

open Function MeasureTheory Finset Polynomial
open scoped BigOperators Classical ContinuousMap Polynomial ENNReal

noncomputable section
namespace PAM4D

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The retained degree in all physical coordinates, before choosing
the anchored profile used to enumerate the diagrams. -/
def uvArityRetainedWhiteEndpoints4 {L : ℝ} [Fact (0 < L)] {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re)
    (m : ℂ) {δ : ℝ} (hδ : 0 < δ) {k : ℕ} (G Q : ℂ[X]) (M n : ℕ)
    (A : Ω → C(PAMTorus L, ℂ)) (z : Fin k × Bool → PAMTorus L) : ℂ :=
  ∑ r ∈ uvDegreeAllocations (Fin k) n,
    uvArityWhiteEndpointCumulant (P := P) hu huRe (fun _ ↦ m) hδ (fun _ ↦ G) (fun _ ↦ Q) (fun _ ↦ M)
      (fun v ↦ (r v : ℕ)) A z

set_option maxHeartbeats 600000 in
theorem orderedAnchoredProfile_uvArityRetainedWhiteEndpoints4 {L : ℝ} [Fact (0 < L)] {u : ℂ}
    (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : ℂ) {δ : ℝ} (hδ : 0 < δ) {k : ℕ}
    (G Q : ℂ[X]) (M n : ℕ) (A : Ω → C(PAMTorus L, ℂ))
    (root : Fin k × Bool) (ord : Fin (k * 2 - 1) ≃ OtherEndpoint root) :
    orderedAnchoredProfile (uvArityRetainedWhiteEndpoints4 (P := P) hu huRe m hδ G Q M n A) root ord =
      uvArityRetainedWhiteEntry4 (P := P) hu huRe m hδ root ord G Q M n A := by
  funext z
  unfold orderedAnchoredProfile uvArityRetainedWhiteEndpoints4 uvArityRetainedWhiteEntry4
  apply Finset.sum_congr rfl
  intro r _
  have hFill : fillEndpoint root (0 : PAMTorus L) (fun j ↦ z (ord.symm j)) = uvArityEndpointAt root ord z := by
    funext j
    by_cases hj : j = root <;> simp only [fillEndpoint, uvArityEndpointAt, dif_pos, dif_neg, hj]
  simp only [uvArityWhiteEndpointCumulant, hFill]

set_option maxHeartbeats 600000 in
/-- The actual retained ultraviolet entry bound holds in the complete
anchored Haar norm that is used by the Wilson contraction sources. -/
theorem uvArityRetainedWhiteEndpoints4_weighted_bound [IsProbabilityMeasure P]
    (p : ℕ) {κ : ℝ} (hκ : 0 < κ) {φ : Coordinates 4 → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {L : ℝ} [Fact (0 < L)] {k : ℕ}
      (_hL : 1 ≤ L) (W : WhiteNoiseLaw (volume : Measure (PAMTorus L)) P)
      {u m : ℂ} {δ : ℝ} (hu : ‖u‖ = 1) (hku : κ ≤ u.re) (_hm : 0 ≤ (m * u).re)
      (hδ : 0 < δ), δ ≤ 1 → ∀ {M : ℕ}, 2 ≤ k →
      ∀ (root : Fin k × Bool) (_ord : Fin (k * 2 - 1) ≃ OtherEndpoint root)
        (g : ℂ) {Q : ℂ[X]}, VanishesBelow 2 Q →
        ∀ {h q : ℝ}, ‖g‖ ^ 2 ≤ h → uvTruncatedCoefficientL1 M Q ≤ q →
        C ^ 2 * ((M : ℝ) + 1) * h ≤ 1 / 2 → C * q ≤ 1 / 2 →
        ∃ (B : ℝ) (hφM : Measurable (torusRealMollifier L φ))
          (hSup : ∀ a, |torusRealMollifier L φ a| ≤ B) (A : Ω → C(PAMTorus L, ℂ)),
          Measurable (Function.uncurry fun a ω => A ω a) ∧
          (∀ a, (fun ω => A ω a) =ᵐ[P] fun ω => (W.evaluate (mollifierNoiseTest hφM hSup a) ω : ℂ)) ∧
          (∑ n ∈ range (M + 1), endpointAnchoredNorm 1 p
            (uvArityRetainedWhiteEndpoints4 (P := P) hu (hκ.trans_le hku) m hδ (k := k) (monomial 1 g) Q M n A)) ≤
              ENNReal.ofReal ((8 * C ^ 4) ^ k * (k.factorial : ℝ) * h ^ (k - 1)) := by
  obtain ⟨C, hC, hNorm⟩ := uvArityRetainedWhiteEntry4_weighted_bound (P := P) p hκ hφ hc
  refine ⟨C, hC, ?_⟩
  intro L hL₀ k hL W u m δ hu hku hm hδ hδ₁ M hk root ord g Q hQ h q hg hq hSmall hBare
  obtain ⟨B, hφM, hSup, A, hMeas, hVersion, _, hBound⟩ :=
    hNorm hL W hu hku hm hδ hδ₁ hk root ord g hQ hg hq hSmall hBare
  refine ⟨B, hφM, hSup, A, hMeas, hVersion, ?_⟩
  let T := PAMTorus L
  let ξ (z : T) (ω : Ω) := (A ω z).re
  let AReal (ω : Ω) : C(T, ℂ) := ⟨fun z ↦ (ξ z ω : ℂ),
    (Complex.continuous_ofReal.comp Complex.continuous_re).comp (A ω).continuous⟩
  have hξ : Measurable (Function.uncurry ξ) := Complex.continuous_re.measurable.comp hMeas
  have hξVersion (a : T) : ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hSup a) :=
    (hVersion a).mono fun ω h ↦ by
      change (A ω a).re = _
      exact (congrArg Complex.re h).trans (Complex.ofReal_re _)
  have hAReal (a : T) : (fun ω ↦ A ω a) =ᵐ[P] fun ω ↦ AReal ω a :=
    (hVersion a).mono fun ω h ↦ by
      change A ω a = ((A ω a).re : ℂ)
      change A ω a = _ at h
      rw [h, Complex.ofReal_re]
  have hA : ∀ᵐ ω ∂P, ∀ a, A ω a = (ξ a ω : ℂ) :=
    (continuousSample_ae_eq hAReal).mono fun _ h a ↦ congrArg (fun f : C(T, ℂ) ↦ f a) h
  have hG : VanishesBelow 1 (monomial 1 g) := fun j hj ↦ coeff_monomial_of_ne _ (Nat.ne_of_gt hj)
  let F (n : ℕ) := uvArityRetainedWhiteEndpoints4 (P := P) hu (hκ.trans_le hku) m hδ (k := k) (monomial 1 g) Q M n A
  have hS (n : ℕ) (a : T) (z : Fin k × Bool → T) : F n (fun j ↦ a + z j) = F n z := by
    change (∑ r ∈ uvDegreeAllocations (Fin k) n, _) = ∑ r ∈ uvDegreeAllocations (Fin k) n, _
    exact Finset.sum_congr rfl fun r _ ↦ uvArityWhiteEndpointCumulant_stationary hL W hφ.continuous hc
      hφM hSup ξ hξ hξVersion A hA hu (hκ.trans_le hku) (fun _ ↦ m) hδ
      (fun _ ↦ hG) (fun _ ↦ hQ) (fun _ ↦ M) (fun v ↦ (r v : ℕ)) root.1 a z
  have hF (n : ℕ) : Measurable (F n) := by
    change Measurable (fun z ↦ ∑ r ∈ uvDegreeAllocations (Fin k) n, _)
    exact Finset.measurable_sum _ fun r _ ↦ uvArityWhiteEndpointCumulant_measurable hL W hφ.continuous hc
      hφM hSup ξ hξ hξVersion A hA hu (hκ.trans_le hku) (fun _ ↦ m) hδ
      (fun _ ↦ hG) (fun _ ↦ hQ) (fun _ ↦ M) (fun v ↦ (r v : ℕ)) root.1
  have hFC (n : ℕ) : Continuous (F n) := by
    change Continuous (fun z ↦ ∑ r ∈ uvDegreeAllocations (Fin k) n, _)
    exact continuous_finset_sum _ fun r _ ↦ uvArityWhiteEndpointCumulant_continuous hL W hφ.continuous hc
      hφM hSup ξ hξ hξVersion A hA hu (hκ.trans_le hku) (fun _ ↦ m) hδ
      (fun _ ↦ hG) (fun _ ↦ hQ) (fun _ ↦ M) (fun v ↦ (r v : ℕ)) root.1
  let N (n : ℕ) := uvWeightedL1 volume (uvExteriorWeight p)
    (uvArityRetainedWhiteEntry4 (P := P) hu (hκ.trans_le hku) m hδ root ord (monomial 1 g) Q M n A)
  have hEq (n : ℕ) : endpointAnchoredNorm 1 p (F n) = ENNReal.ofReal (N n) := by
    rw [endpointAnchoredNorm_eq_uvWeightedL1_of_continuous zero_lt_one p (F n) (hF n) (hFC n) (hS n) root ord,
      uvScaledExteriorWeight_one, orderedAnchoredProfile_uvArityRetainedWhiteEndpoints4]
  have hN (n : ℕ) : 0 ≤ N n := integral_nonneg fun z ↦
    mul_nonneg (zero_le_one.trans (uvExteriorWeight_one_le p z)) (norm_nonneg _)
  change (∑ n ∈ range (M + 1), endpointAnchoredNorm 1 p (F n)) ≤ _
  simp_rw [hEq, ← ENNReal.ofReal_sum_of_nonneg (fun n _ ↦ hN n)]
  exact ENNReal.ofReal_le_ofReal hBound

end PAM4D
