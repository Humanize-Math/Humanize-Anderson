import PAM4D.WilsonSectorEntryBudget
import PAM4D.WilsonSectorArityCap
import PAM4D.WilsonActualUVEntry

/-! Initial higher-arity budget of the actual mixed-sector Wilson trajectory. -/

open Function MeasureTheory Finset Polynomial
open scoped BigOperators Classical ContinuousMap Polynomial ENNReal
noncomputable section
namespace PAM4D
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

set_option maxHeartbeats 1500000 in
theorem wilsonSectorLogArityCap_actual_uv (p : ℕ) {κ : ℝ} (hκ : 0 < κ) {φ : Coordinates 4 → ℝ}
    (hφ : Continuous φ) (hcφ : HasCompactSupport φ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {V : Type} [Fintype V] [Nonempty V] {L ε ρ γ a δ : ℝ}
      [Fact (0 < L)] [Fact (0 < L/ε)] (hL : 1 ≤ L) (hε : 0 < ε) (hε₁ : ε ≤ 1) (hερ : ε ≤ ρ)
      (hγ : 0 < γ) (ha : 0 < a) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (W : WhiteNoiseLaw (volume : Measure (PAMTorus L)) P)
      {B B' : ℝ} (hM : Measurable (torusRealMollifier L (uvDilationRealMollifier ε φ)))
      (hB : ∀ a, |torusRealMollifier L (uvDilationRealMollifier ε φ) a| ≤ B)
      (hM' : Measurable (torusRealMollifier (L/ε) φ))
      (hB' : ∀ a, |torusRealMollifier (L/ε) φ a| ≤ B')
      (ξ : PAMTorus L → Ω → ℝ) (hξ : Measurable (uncurry ξ))
      (hVer : ∀ x, ξ x =ᵐ[P] W.evaluate (mollifierNoiseTest hM hB x))
      (A : Ω → C(PAMTorus L,ℂ)) (hA : ∀ᵐ ω ∂P, ∀ x, A ω x = (ξ x ω : ℂ))
      (M k : ℕ) (hk : 2 ≤ k) (u m g : V → ℂ) (Q : V → ℂ[X])
      (hu : ∀ i, ‖u i‖ = 1) (huR : ∀ i, κ ≤ (u i).re) (hm : ∀ i, 0 < (m i*u i).re) (hQ : ∀ j, VanishesBelow 2 (Q j))
      {h q : ℝ}, 0 ≤ h → 0 ≤ q → (∀ j, ‖g j‖ ^ 2 ≤ h) →
      (∀ j, uvTruncatedCoefficientL1 M (uvDilationBare ε (Q j)) ≤ q) →
      C ^ 2 * ((M : ℝ) + 1) * h ≤ 1/2 → C * q ≤ 1/2 →
      wilsonSectorLogArityCap (P := P) p u m hu (fun i ↦ hκ.trans_le (huR i)) hm hε hδ ρ γ a
        (fun i ↦ monomial 1 (g i)) Q M A k 0 ≤ ENNReal.ofReal ((8*C^4)^k*(k.factorial:ℝ)*h^(k-1)) := by
  obtain ⟨C,hC,hClass⟩ := wilsonSectorEntryBudget_classBound (P := P) p true hκ hφ hcφ
  refine ⟨C,hC,?_⟩
  intro V _ _ L ε ρ γ a δ _ _ hL hε hε₁ hερ hγ ha hδ hδ₁ W B B' hM hB hM' hB' ξ hξ hVer A hA M k hk
    u m g Q hu huR hm hQ h q hh hq hg hqM hSmall hBare
  have h := hClass hL hε hε₁ hδ hδ₁ W hM hB hM' hB' ξ hξ hVer A hA M k hk u m g Q hu huR
    (fun i ↦ (hm i).le) hQ hh hq hg hqM
  simp only [true_or, if_true] at h
  simp_rw [Finset.filter_true_of_mem (fun _ _ => trivial)] at h
  unfold wilsonSectorLogArityCap wilsonFiniteArityNorm
  apply iSup_le
  intro d
  have hr : wilsonLogRadius ε 0 = ε := by simp [wilsonLogRadius]
  rw [hr]
  change (∑ n ∈ wilsonRetainedSlotDegrees (Fin k) M,
    aritySpatialScale ε (Fintype.card (Fin k)) * endpointAnchoredNorm ε p
      (wilsonSectorLogEndpointDensity (P := P) (u ∘ d) (m ∘ d) (fun i ↦ hu (d i))
        (fun i ↦ hκ.trans_le (huR (d i))) (fun i ↦ hm (d i)) hε hδ ρ γ a
        (fun i ↦ monomial 1 (g (d i))) (Q ∘ d) (fun _ ↦ M) (fun i ↦ (n i : ℕ)) A 0)) ≤ _
  rw [Fintype.card_fin]
  simp_rw [wilsonSectorLogEndpointDensity_zero (u ∘ d) (m ∘ d) (fun i ↦ hu (d i))
      (fun i ↦ hκ.trans_le (huR (d i))) (fun i ↦ hm (d i)) hε hδ hερ hγ ha]
  exact (le_iSup _ d).trans (h.trans
    (ENNReal.ofReal_le_ofReal (uvRetainedConnectedCounts_majorant hC hh hq hk hSmall hBare)))

end PAM4D
