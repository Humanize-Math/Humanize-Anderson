import FixedMass.PhysicalOrdinaryMassClockStability
import FixedMass.CovarianceClockReference
import FixedMass.CovarianceClockIntegralBudget

/-! Comparison of the actual ordinary covariance with the exact
reference profile at logarithmic clock time. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass Classical Interval

noncomputable section
namespace FixedMass

local instance physicalOrdinaryMassClockReferenceUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2300000 in
theorem exists_physicalOrdinaryMassClock_reference_stability {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1 / 4) :
    ∃ C K H Kb : ℝ, 0 ≤ C ∧ 0 ≤ K ∧ 0 ≤ H ∧ 0 ≤ Kb ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {m r₀ ε B δ θ : ℝ} (hm : 0 < m) (hr₀ : 0 < r₀) (hε : 0 < ε) (hB : 0 ≤ B)
      (hδ : 0 < δ) (hθ : 0 < θ) (strength counterterm L : ℝ)
      (hStrength : 0 < strength) (hCrit : strength < lambdaCritical) (hL : 0 < L)
      (n : ℕ) (Q : (j : ℕ) → Fin j → ScreeningRadius) (t : ℕ → ℝ)
      (ht : StrictMono t) (h₀ : t 0 = 0) {S : ℝ} (hS : t n ≤ S) (hSL : S ≤ L)
      {A M Z₀ Z₁ W₀ W₁ D Jₕ Jᵦ : ℝ}
      (hA : 0 ≤ A) (hM : 0 ≤ M) (hZ₀ : 0 ≤ Z₀) (hZ₁ : 0 ≤ Z₁)
      (hW₀ : 0 ≤ W₀) (hW₁ : 0 ≤ W₁) (hD : 0 ≤ D) (hJₕ : 0 ≤ Jₕ) (hJᵦ : 0 ≤ Jᵦ)
      (hRef : (strength^2/L)/discriminant strength ≤ M),
      let q (s : ℝ) : ℂ := covarianceClockReference strength L s
      let μ (j : ℕ) := physicalScreeningProductLaw P L (Q j)
      let init := clampedScreeningInitial hB strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let U (j : ℕ) := physicalScreeningValidOnProduct hm init (Q j)
      let raw (j : ℕ) := physicalScreeningOnProduct m hm init (Q j)
      let r (s : ℝ) := Real.exp s*r₀
      let V (j : ℕ) := ordinaryEffectivePath hm r₀ (raw j).operator
      let a (j : ℕ) (s : ℝ) := ((r s)^2 : ℝ)*physicalArityFullMass (μ j) hθ (V j s) 1
      let b (j : ℕ) (s : ℝ) := physicalArityFullMass (μ j) hθ (V j s) 2
      let hT (s : ℝ) := mul_pos hα (cutoffTime_pos hr₀ s)
      let Z (j : ℕ) (s : ℝ) := ordinaryCumulantNorm 2 (r s) (removeCumulantDiagonal (α*(r s)^2)
        (physicalRelativeCumulant (μ j) (hT s) (fun _ : Fin 2 ↦ V j s) coarseCovarianceOrder))
      let W₃ (j : ℕ) (s : ℝ) := ordinaryCumulantNorm 3 (r s)
        (physicalThirdDefectAtHeat (μ j) (r₀ := r₀) hm (hT s) (raw j).operator s)
      let h (j : ℕ) (s : ℝ) := a j s+(heatContractionConstant : ℝ)*b j s
      let c (j : ℕ) := if j=n then S else t (j+1)
      let τ := (r S)^2
      let I₀ := heatContractionConstant
      let E₀ := C*Z₀+(16*K+2*I₀*m)*τ*M+2*A^2+I₀*D
      let E₁ := C*Z₁
      let F (s : ℝ) := Real.exp (-2*(S-s))*‖h n S‖+(E₀+E₁*Real.exp (-2*s))/2+(n : ℝ)*Jₕ
      let R₀ := (H*W₀+8*M*(E₀/2+(n : ℝ)*Jₕ)+Kb*(1+m)*τ*M^2)*S+
        H*W₁+2*M*E₁+4*M*‖h n S‖
      τ ≤ 1/2 →
      (∀ j ≤ n, (r (c j))^2 ≤ (1+δ/2)*(r (t j))^2) →
      (∀ j ≤ n, ∀ ω, physicalScreeningGapAt m hm (mul_pos (Real.exp_pos (t j)) hr₀) (3*δ) ((U j).operator ω)) →
      (∀ j ≤ n, ∀ s ∈ Icc (t j) (c j), ‖b j s‖ ≤ M) →
      (∀ j ≤ n, ∀ s ∈ Ioo (t j) (c j), ‖a j s‖ ≤ A ∧ Z j s ≤ Z₀+Z₁*Real.exp (-2*s) ∧
        W₃ j s ≤ W₀+W₁*Real.exp (-s) ∧ ‖deriv (b j) s‖ ≤ D) →
      (∀ j < n, ‖h (j+1) (t (j+1))-h j (t (j+1))‖ ≤ Jₕ) →
      (∀ j < n, ‖b (j+1) (t (j+1))-b j (t (j+1))‖ ≤ Jᵦ) →
      ∀ s ∈ Icc 0 S,
        ‖h (screeningClockPrefixIndex t n s) s‖ ≤ F s ∧
        ‖b (screeningClockPrefixIndex t n s) s-q s‖ ≤
          (R₀+(n : ℝ)*Jᵦ+‖b 0 0-q 0‖)*Real.exp ((2*rgCoefficient*M)*s) := by
  obtain ⟨C,K,H,Kb,hC,hK,hH,hKb,hFlow⟩ := exists_physicalOrdinaryMassClock_stability hα hα'
  refine ⟨C,K,H,Kb,hC,hK,hH,hKb,?_⟩
  intro Ω _ P _ φ W m r₀ ε B δ θ hm hr₀ hε hB hδ hθ strength counterterm L hStrength hCrit hL n Q t ht h₀
    S hS hSL A M Z₀ Z₁ W₀ W₁ D Jₕ Jᵦ hA hM hZ₀ hZ₁ hW₀ hW₁ hD hJₕ hJᵦ hRef
    q μ init U raw r V a b hT Z W₃ h c τ I₀ E₀ E₁ F R₀ hHalf hRatio hPost hBmass hSmall hJumpH hJumpB
  let E (s : ℝ) := H*(W₀+W₁*Real.exp (-s))+8*M*F s+Kb*(1+m)*τ*M^2
  have hNS : 0 ≤ S := h₀ ▸ (ht.monotone (Nat.zero_le n)).trans hS
  have hqC : ContinuousOn q (Icc 0 S) := by
    intro s hs
    have hh := (hasDerivAt_covarianceClockReference hStrength hCrit hL (hs.2.trans hSL)).ofReal_comp
    exact hh.continuousAt.continuousWithinAt
  have hqB (s : ℝ) (hs : s ∈ Icc 0 S) : ‖q s‖ ≤ M := by
    obtain ⟨h₁,h₂⟩ := covarianceClockReference_bounds hStrength hCrit hL (hs.2.trans hSL)
    dsimp only [q]
    rw [Complex.norm_real,Real.norm_of_nonneg h₁]
    exact h₂.trans hRef
  have hqE := (covarianceClockReference_integral hStrength hCrit hL hNS hSL).2
  have hBound := @hFlow Ω _ P _ φ W m r₀ ε B δ θ hm hr₀ hε hB hδ hθ strength counterterm L n Q t ht h₀ S hS
    A M Z₀ Z₁ W₀ W₁ D Jₕ Jᵦ hA hM hZ₀ hZ₁ hW₀ hW₁ hD hJₕ hJᵦ q
    hHalf hRatio hPost hBmass hSmall hJumpH hJumpB hqC hqB hqE
  let d₀ := H*W₀+8*M*(E₀/2+(n : ℝ)*Jₕ)+Kb*(1+m)*τ*M^2
  let d₁ := H*W₁
  let d₂ := 4*M*E₁
  let d₃ := 8*M*‖h n S‖
  have he : E = fun s ↦ d₀+d₁*Real.exp (-s)+d₂*Real.exp (-2*s)+d₃*Real.exp (-2*(S-s)) := by
    funext s
    dsimp only [E,F,d₀,d₁,d₂,d₃]
    ring
  have hE : (∫ s in (0 : ℝ)..S,E s) ≤ R₀ := by
    rw [he]
    refine (covarianceClock_integral_budget hNS (B := d₁) (C := d₂) (D := d₃)
      (by dsimp only [d₁]; positivity) (by dsimp only [d₂,E₁]; positivity) (by dsimp only [d₃]; positivity)).trans_eq ?_
    dsimp only [R₀,d₀,d₁,d₂,d₃]
    ring
  intro s hs
  have hs' := hBound s hs
  change ‖h (screeningClockPrefixIndex t n s) s‖ ≤ F s ∧
    ‖b (screeningClockPrefixIndex t n s) s-q s‖ ≤
      ((∫ u in (0 : ℝ)..S,E u)+(n : ℝ)*Jᵦ+‖b 0 0-q 0‖)*Real.exp ((2*rgCoefficient*M)*s) at hs'
  exact ⟨hs'.1,hs'.2.trans (mul_le_mul_of_nonneg_right (add_le_add_right (add_le_add_right hE _) _) (Real.exp_nonneg _))⟩

end FixedMass
