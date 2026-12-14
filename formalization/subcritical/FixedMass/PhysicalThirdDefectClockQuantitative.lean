import FixedMass.PhysicalThirdDefectPrefixQuantitative
import FixedMass.ScreeningClockIndex

/-! The refined third defect simultaneously on every physical ordinary
clock piece, with the microscopic decay and the true screening jumps. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass Classical ENNReal Interval

noncomputable section
namespace FixedMass

local instance physicalThirdDefectClockQuantitativeUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 3700000 in
theorem exists_physicalThirdDefectClock_quantitative {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m δ α A B c M : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hα' : α ≤ 1 / 4) (hA : 0 ≤ A) (hB : 16 ≤ B)
    (hc : 0 < c) (hM : 0 ≤ M) (N : ℕ) :
    ∃ C J L₀ : ℝ, 0 ≤ C ∧ 0 ≤ J ∧ 1 ≤ L₀ ∧
      ∀ (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
        {r₀ ε Bclamp L : ℝ} (hr₀ : 0 < r₀) (hε : 0 < ε) (hBclamp : 0 ≤ Bclamp),
      L₀ ≤ L → ∀ (strength counterterm : ℝ) (n : ℕ)
      (Q : (j : ℕ) → Fin j → ScreeningRadius) (a : ℕ → ℝ) (ha : Monotone a)
      {Tmax : ℝ}, a n ≤ Tmax → a 0 = 0 → ∀ {Q₁ Q₂ Q₃ Q₄ Z₀ Z₁ M₀ D I : ℝ},
      0 ≤ Q₁ → 0 ≤ Q₂ → 0 ≤ Q₃ → 0 ≤ Q₄ → 0 ≤ Z₀ → 0 ≤ Z₁ → 0 ≤ M₀ → 0 ≤ D → 0 ≤ I → 2*M₀ ≤ M →
      let r (s : ℝ) := Real.exp s*r₀
      let hr (s : ℝ) := mul_pos (Real.exp_pos s) hr₀
      let h (s : ℝ) := mul_pos hα (cutoffTime_pos hr₀ s)
      let U := clampedScreeningInitial hBclamp strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let μ (j : ℕ) := physicalScreeningProductLaw P L (Q j)
      let U' (j : ℕ) := physicalScreeningOnProduct m hm U (Q j)
      let Uv (j : ℕ) := physicalScreeningValidOnProduct hm U (Q j)
      let V (j : ℕ) := ordinaryEffectivePath hm r₀ (Uv j).operator
      let S (j : ℕ) := Q (j+1) (Fin.last j)
      let F (T : ℝ) (j : ℕ) := physicalThirdDefectAtHeat (μ j) (r₀ := r₀) hm (h T) (U' j).operator
      let b (T : ℝ) (j : ℕ) (s : ℝ) := physicalArityFullMass (μ j) (h T) (V j s) 2
      let db (T : ℝ) (j : ℕ) (s : ℝ) := ∫ x : Fin 2 × Bool → UnitTorus,
        physicalFrozenCumulantGenerator (μ j) hm hr₀ (h T) (Uv j).operator x s
      let q (j : ℕ) (s : ℝ) := physicalArityProfile (μ j) (h s) (V j s) (r s) 8
      let Z (j : ℕ) (s : ℝ) := ordinaryCumulantNorm 2 (r s)
        (removeCumulantDiagonal (α*cutoffTime r₀ s)
          (physicalRelativeCumulant (μ j) (h s) (fun _ : Fin 2 ↦ V j s) coarseCovarianceOrder))
      let β (j : ℕ) := if j = n then Tmax else a (j+1)
      r Tmax ≤ 1 →
      (∀ j < n, Q (j+1) ∘ Fin.castSucc = Q j) →
      (∀ j < n, (S j).radius = r (a (j+1))) →
      (∀ j ≤ n, (r (β j))^2 ≤ (1+δ/2)*(r (a j))^2) →
      (∀ j ≤ n, ∀ ω, physicalScreeningGapAt m hm (hr (a j)) (3*δ) ((Uv j).operator ω)) →
      (∀ j < n, 2*Real.pi*(S j).radius ≤ 1 ∧ 4*(α*(S j).radius^2) ≤ 1 ∧
        (S j).width = B*(S j).radius ∧ (S j).width ≤ 8 ∧ 0 < (S j).delta ∧
        screeningScheduleInputReach (Q (j+1))+ε*φ.radius ≤ A*(S j).radius) →
      (∀ j < n, (μ j) {p | screeningEnergy m hm (S j) (U' j) p 0 < 5*(S j).delta} ≤
        ENNReal.ofReal (Real.exp (-(c*L)))) →
      (∀ j ≤ n, ∀ s ∈ Icc (a j) (β j), ∀ T, ‖b T j s‖ ≤ M₀) →
      (∀ j ≤ n, ∀ s ∈ Ioo (a j) (β j), q j s 1 ≤ ENNReal.ofReal Q₁ ∧
        q j s 2 ≤ ENNReal.ofReal (Q₂+Z j s) ∧ q j s 3 ≤ ENNReal.ofReal Q₃ ∧ q j s 4 ≤ ENNReal.ofReal Q₄ ∧
        Z j s ≤ Z₀+Z₁*Real.exp (-2*s) ∧ ∀ T, ‖db T j s‖ ≤ D) →
      (∀ T ∈ Icc 0 Tmax, ordinaryCumulantNorm 3 (r T) (F T 0 0) ≤ I*Real.exp (-2*T)) →
      let B₂ := 2*Q₂+3*(Z₀+Z₁)
      let E₀ := Q₄+Q₁*Q₃+Z₀*B₂+(m*(r Tmax)^2)*M₀^2+2*M₀*D
      let E₁ := Z₁*B₂
      ∀ j ≤ n, ∀ T ∈ Icc (a j) (β j), ordinaryCumulantNorm 3 (r T) (F T j T) ≤
        C*E₀/2+(n : ℝ)*J*L⁻¹^N+(I+C*E₁)*Real.exp (-T) := by
  obtain ⟨C,J,L₀,hC,hJ,hL₀,hFlow⟩ := exists_physicalThirdDefectPrefix_quantitative (P := P)
    hm hδ hα hα' hA hB hc hM N
  refine ⟨C,J,L₀,hC,hJ,hL₀,?_⟩
  intro φ W r₀ ε Bclamp L hr₀ hε hBclamp hL strength counterterm n Q a ha Tmax hnT h₀
    Q₁ Q₂ Q₃ Q₄ Z₀ Z₁ M₀ D I hQ₁ hQ₂ hQ₃ hQ₄ hZ₀ hZ₁ hM₀ hD hI hMJump
    r hr h U μ U' Uv V S F b db q Z β hRT hPrefix hRadius hRatio hPost hGeom hRare
    hMass hBudget hInit B₂ E₀ E₁ j hj T hT
  let β' (k : ℕ) := if k=j then T else a (k+1)
  have hMon : Monotone r := fun _ _ hab ↦ mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hab) hr₀.le
  have hβ (k : ℕ) (hk : k ≤ j) : β' k ≤ β k := by
    by_cases h : k=j
    · subst k
      exact (if_pos rfl).le.trans hT.2
    · have hNe : k ≠ n := ne_of_lt ((lt_of_le_of_ne hk h).trans_le hj)
      simp only [β',β,if_neg h,if_neg hNe,le_refl]
  have hTmax : T ≤ Tmax := hT.2.trans (by
    by_cases h : j=n
    · exact (if_pos h).le
    · exact (if_neg h).le.trans ((ha (lt_of_le_of_ne hj h)).trans hnT))
  have hT₀ : 0 ≤ T := h₀ ▸ (ha (Nat.zero_le j)).trans hT.1
  have hSmall (k : ℕ) (hk : k ≤ j) : (r (β' k))^2 ≤ (1+δ/2)*(r (a k))^2 :=
    (pow_le_pow_left₀ (hr _).le (hMon (hβ k hk)) 2).trans (hRatio k (hk.trans hj))
  have hJump (k : ℕ) (hk : k < j) : ‖b T k (a (k+1))‖+‖b T (k+1) (a (k+1))‖ ≤ M := by
    have hk' : k < n := hk.trans_le hj
    have hEnd : a (k+1) ≤ β (k+1) := by
      by_cases h : k+1=n
      · simpa only [β,h,if_pos rfl] using hnT
      · simpa only [β,if_neg h] using ha (Nat.le_succ (k+1))
    have h₁ := hMass k hk'.le (a (k+1)) ⟨ha (Nat.le_succ k),(if_neg hk'.ne).symm.le⟩ T
    have h₂ := hMass (k+1) hk' (a (k+1)) ⟨le_rfl,hEnd⟩ T
    exact (add_le_add h₁ h₂).trans ((show M₀+M₀=2*M₀ by ring).le.trans hMJump)
  let E₀' := Q₄+Q₁*Q₃+Z₀*B₂+(m*(r T)^2)*M₀^2+2*M₀*D
  have hE : E₀' ≤ E₀ := by
    dsimp only [E₀',E₀]
    exact add_le_add_right (add_le_add_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hr T).le (hMon hTmax) 2) hm.le) (sq_nonneg _)) _) _
  have hF : ordinaryCumulantNorm 3 (r T) (F T j T) ≤ ordinaryCumulantNorm 3 (r T) (F T 0 (a 0))+
      C*(E₀'/2+E₁*Real.exp (-T))+(j : ℝ)*J*L⁻¹^N := by
    refine @hFlow φ W r₀ ε Bclamp L hr₀ hε hBclamp hL strength counterterm j Q a ha T hT.1 h₀
      Q₁ Q₂ Q₃ Q₄ Z₀ Z₁ M₀ D hQ₁ hQ₂ hQ₃ hQ₄ hZ₀ hZ₁ hM₀ hD
      ((hMon hTmax).trans hRT) (fun k hk ↦ hPrefix k (hk.trans_le hj))
      (fun k hk ↦ hRadius k (hk.trans_le hj)) hSmall (fun k hk ↦ hPost k (hk.trans hj))
      (fun k hk ↦ hGeom k (hk.trans_le hj)) (fun k hk ↦ hRare k (hk.trans_le hj)) hJump ?_
    intro k hk s hs
    have hs' : s ∈ Ioo (a k) (β k) := ⟨hs.1,hs.2.trans_le (hβ k hk)⟩
    obtain ⟨h1,h2,h3,h4,hZ,hD'⟩ := hBudget k (hk.trans hj) s hs'
    exact ⟨h1,h2,h3,h4,hZ,hMass k (hk.trans hj) s (Ioo_subset_Icc_self hs') T,hD' T⟩
  rw [h₀] at hF
  have hExp : Real.exp (-2*T) ≤ Real.exp (-T) := Real.exp_le_exp.mpr (by linarith only [hT₀])
  have hI' := (hInit T ⟨hT₀,hTmax⟩).trans (mul_le_mul_of_nonneg_left hExp hI)
  have hLpow : 0 ≤ L⁻¹^N := pow_nonneg (inv_nonneg.mpr (zero_le_one.trans (hL₀.trans hL))) _
  have hJ' : (j : ℝ)*J*L⁻¹^N ≤ (n : ℝ)*J*L⁻¹^N :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hJ) hLpow
  refine hF.trans ((add_le_add (add_le_add hI' (mul_le_mul_of_nonneg_left
    (add_le_add_right (div_le_div_of_nonneg_right hE (by norm_num)) _) hC)) hJ').trans_eq ?_)
  ring

end FixedMass
