import FixedMass.PhysicalOrdinaryMassRiccatiInterval
import FixedMass.BackwardMeanClockTransient

/-! The ordinary mean cancellation used by the marked response, obtained
backwards on the same physical stages and with both boundary effects retained. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance physicalMarkedOrdinaryMeanUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2300000 in
theorem exists_physicalOrdinaryMeanClock_cancellation_on_open_pieces {α : ℝ}
    (hα : 0 < α) (hα' : α ≤ 1/4) :
    ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {m r₀ ε B δ θ : ℝ} (hm : 0 < m) (hr₀ : 0 < r₀) (hε : 0 < ε) (hB : 0 ≤ B)
      (hδ : 0 < δ) (hθ : 0 < θ) (strength counterterm L : ℝ)
      (n : ℕ) (Q : (j : ℕ) → Fin j → ScreeningRadius) (t : ℕ → ℝ)
      (ht : Monotone t) (h₀ : t 0 = 0) {S : ℝ} (hS : t n ≤ S)
      {A M Z₀ Z₁ D Jₕ : ℝ}
      (hA : 0 ≤ A) (hM : 0 ≤ M) (hZ₀ : 0 ≤ Z₀) (hZ₁ : 0 ≤ Z₁) (hD : 0 ≤ D) (hJₕ : 0 ≤ Jₕ),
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
      let h (j : ℕ) (s : ℝ) := a j s+(heatContractionConstant : ℝ)*b j s
      let c (j : ℕ) := if j=n then S else t (j+1)
      let τ := (r S)^2
      let I₀ := heatContractionConstant
      let E₀ := C*Z₀+(16*K+2*I₀*m)*τ*M+2*A^2+I₀*D
      let E₁ := C*Z₁
      τ ≤ 1/2 →
      (∀ j ≤ n, (r (c j))^2 ≤ (1+δ/2)*(r (t j))^2) →
      (∀ j ≤ n, ∀ ω, physicalScreeningGapAt m hm (mul_pos (Real.exp_pos (t j)) hr₀) (3*δ) ((U j).operator ω)) →
      (∀ j ≤ n, ∀ s ∈ Icc (t j) (c j), ‖b j s‖ ≤ M) →
      (∀ j ≤ n, ∀ s ∈ Ioo (t j) (c j), ‖a j s‖ ≤ A ∧ Z j s ≤ Z₀+Z₁*Real.exp (-2*s) ∧ ‖deriv (b j) s‖ ≤ D) →
      (∀ j < n, ‖h (j+1) (t (j+1))-h j (t (j+1))‖ ≤ Jₕ) →
      ∀ j ≤ n, ∀ s ∈ Ioo (t j) (c j), ‖h j s‖ ≤
        Real.exp (-2*(S-s))*‖h n S‖+(E₀+E₁*Real.exp (-2*s))/2+(n : ℝ)*Jₕ := by
  obtain ⟨C,K,H,Kb,hC,hK,hH,hKb,hFlow⟩ := exists_physicalOrdinaryMassRiccatiInterval_le hα hα'
  refine ⟨C,K,hC,hK,?_⟩
  intro Ω _ P _ φ W m r₀ ε B δ θ hm hr₀ hε hB hδ hθ strength counterterm L n Q t ht h₀ S hS
    A M Z₀ Z₁ D Jₕ hA hM hZ₀ hZ₁ hD hJₕ μ init U raw r V a b hT Z h c τ I₀ E₀ E₁
    hHalf hRatio hPost hBmass hSmall hJumpH
  have hr (s : ℝ) : 0 < r s := mul_pos (Real.exp_pos _) hr₀
  have hrM : Monotone r := fun _ _ hab ↦ mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hab) hr₀.le
  have hc (j : ℕ) (hj : j ≤ n) : c j ≤ S := by
    by_cases h : j=n
    · simp only [c,h,if_pos rfl,le_refl]
    · simp only [c,if_neg h]
      exact (ht (lt_of_le_of_ne hj h)).trans hS
  have hτ (j : ℕ) (hj : j ≤ n) : (r (c j))^2 ≤ τ :=
    pow_le_pow_left₀ (hr (c j)).le (hrM (hc j hj)) _
  have hPieces (j : ℕ) (hj : j ≤ n) := @hFlow Ω _ P _ φ W m r₀ ε B δ θ hm hr₀ hε hB hδ hθ
    strength counterterm L j (Q j) (t j) (c j) ((hτ j hj).trans hHalf) (hRatio j hj) (hPost j hj)
  have hI₀ : 0 ≤ I₀ := heatContractionConstant_pos.le
  have hE₀ : 0 ≤ E₀ := by dsimp only [E₀]; positivity
  have hE₁ : 0 ≤ E₁ := mul_nonneg hC hZ₁
  have hCoeff : 0 ≤ 16*K+2*I₀*m := by positivity
  have hBackward (j : ℕ) (hj : j ≤ n) (s : ℝ) (hs : s ∈ Ioo (t j) (c j)) :
      DifferentiableAt ℝ (h j) s ∧ ‖deriv (h j) s-2*h j s‖ ≤ E₀+E₁*Real.exp (-2*s) := by
    have hs' := Ioo_subset_Icc_self hs
    obtain ⟨hh,hb,hDh,hDb⟩ := (hPieces j hj).2.2 s hs'
    change ‖deriv (h j) s-2*h j s‖ ≤ C*Z j s+(16*K+2*I₀*m)*(r s)^2*‖b j s‖+
      2*‖a j s‖^2+I₀*‖deriv (b j) s‖ at hDh
    obtain ⟨hAs,hZs,hDs⟩ := hSmall j hj s hs
    refine ⟨hh.differentiableAt,hDh.trans ?_⟩
    have hR : (r s)^2 ≤ τ := (pow_le_pow_left₀ (hr s).le (hrM hs.2.le) 2).trans (hτ j hj)
    have hHeat := mul_le_mul (mul_le_mul_of_nonneg_left hR hCoeff) (hBmass j hj s hs') (norm_nonneg _)
      (mul_nonneg hCoeff (sq_nonneg _))
    have hAA := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hAs 2) (by norm_num : (0:ℝ) ≤ 2)
    calc
      _ ≤ C*(Z₀+Z₁*Real.exp (-2*s))+(16*K+2*I₀*m)*τ*M+2*A^2+I₀*D :=
        add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hZs hC) hHeat) hAA)
          (mul_le_mul_of_nonneg_left hDs hI₀)
      _ = _ := by dsimp only [E₀,E₁]; ring
  intro j hj s hs
  have hIdx : screeningClockPrefixIndex t n s = j := by
    refine screeningClockPrefixIndex_eq_of_mem ht hj hs.1.le ?_
    by_cases h : j=n
    · exact Or.inl h
    · exact Or.inr (by simpa only [c,if_neg h] using hs.2)
  have hsS : s ∈ Icc (t 0) S := ⟨(ht (Nat.zero_le j)).trans hs.1.le,hs.2.le.trans (hc j hj)⟩
  have hMean := backwardComplexMeanClock_bound_of_transient n ht hS hJₕ hE₀ hE₁
    (fun j hj ↦ (hPieces j hj).1) hBackward hJumpH s hsS
  rwa [hIdx] at hMean

end FixedMass
