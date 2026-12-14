import FixedMass.PhysicalCovarianceClockForcing
import FixedMass.PhysicalThirdDefectClockQuantitative
import FixedMass.PhysicalOrdinaryMassPrefixJump
import FixedMass.PhysicalOrdinaryMassClockReference

/-! Closing the ordinary diagonal masses once the arity bounds and
the microscopic third profile are known. The derivative, third
remainder and both mass jumps use the same physical prefix laws. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass Classical ENNReal Interval

noncomputable section
namespace FixedMass

local instance physicalOrdinaryMassFromArityUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 5300000 in
theorem exists_physicalOrdinaryMassClock_of_arity_bounds {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m δ α G B c Mcap : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hα' : α ≤ 1/4) (hG : 0 ≤ G)
    (hB : 16 ≤ B) (hc : 0 < c) (hMcap : 0 ≤ Mcap) (N : ℕ) :
    ∃ Cb C₃ J₃ Jm C K H Kb L₀ : ℝ,
      0 ≤ Cb ∧ 0 ≤ C₃ ∧ 0 ≤ J₃ ∧ 0 ≤ Jm ∧ 0 ≤ C ∧ 0 ≤ K ∧ 0 ≤ H ∧ 0 ≤ Kb ∧ 1 ≤ L₀ ∧
    ∀ (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {r₀ ε Bclamp L : ℝ} (hr₀ : 0 < r₀) (hε : 0 < ε) (hBclamp : 0 ≤ Bclamp),
    L₀ ≤ L → ∀ (strength counterterm : ℝ), 0 < strength → strength < lambdaCritical → ∀ (n : ℕ)
    (Q : (j : ℕ) → Fin j → ScreeningRadius) (t : ℕ → ℝ) (ht : StrictMono t) (h₀ : t 0 = 0)
    {S : ℝ}, t n ≤ S → S ≤ L → ∀ {A M Q₁ Q₂ Q₃ Q₄ Z₀ Z₁ I : ℝ},
    0 ≤ A → 0 ≤ M → M ≤ Mcap → 0 ≤ Q₁ → 0 ≤ Q₂ → 0 ≤ Q₃ → 0 ≤ Q₄ →
    0 ≤ Z₀ → 0 ≤ Z₁ → 0 ≤ I → (strength^2/L)/discriminant strength ≤ M →
    let r (s : ℝ) := Real.exp s*r₀
    let hr (s : ℝ) := mul_pos (Real.exp_pos s) hr₀
    let hT (s : ℝ) := mul_pos hα (cutoffTime_pos hr₀ s)
    let hθ := mul_pos hα (sq_pos_of_pos (hr S))
    let μ (j : ℕ) := physicalScreeningProductLaw P L (Q j)
    let init := clampedScreeningInitial hBclamp strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
    let U (j : ℕ) := physicalScreeningValidOnProduct hm init (Q j)
    let raw (j : ℕ) := physicalScreeningOnProduct m hm init (Q j)
    let V (j : ℕ) := ordinaryEffectivePath hm r₀ (U j).operator
    let Vraw (j : ℕ) := ordinaryEffectivePath hm r₀ (raw j).operator
    let a (j : ℕ) (s : ℝ) := (r s)^2*‖physicalArityFullMass (μ j) (hT s) (V j s) 1‖
    let b (j : ℕ) (s : ℝ) := physicalArityFullMass (μ j) (hT s) (V j s) 2
    let b₀ (j : ℕ) (s : ℝ) := physicalArityFullMass (μ j) hθ (Vraw j s) 2
    let a₀ (j : ℕ) (s : ℝ) := ((r s)^2 : ℝ)*physicalArityFullMass (μ j) hθ (Vraw j s) 1
    let h (j : ℕ) (s : ℝ) := a₀ j s+(heatContractionConstant : ℝ)*b₀ j s
    let q (j : ℕ) (s : ℝ) := physicalArityProfile (μ j) (hT s) (V j s) (r s) 8
    let Z (j : ℕ) (s : ℝ) := ordinaryCumulantNorm 2 (r s) (removeCumulantDiagonal (α*cutoffTime r₀ s)
      (physicalRelativeCumulant (μ j) (hT s) (fun _ : Fin 2 ↦ V j s) coarseCovarianceOrder))
    let F (T : ℝ) (j : ℕ) := physicalThirdDefectAtHeat (μ j) (r₀ := r₀) hm (hT T) (raw j).operator
    let last (j : ℕ) := Q (j+1) (Fin.last j)
    let β (j : ℕ) := if j=n then S else t (j+1)
    (r S)^2 ≤ 1/2 →
    (∀ j < n, Q (j+1) ∘ Fin.castSucc = Q j) →
    (∀ j < n, (last j).radius = r (t (j+1))) →
    (∀ j ≤ n, (r (β j))^2 ≤ (1+δ/2)*(r (t j))^2) →
    (∀ j ≤ n, ∀ p, physicalScreeningGapAt m hm (hr (t j)) (3*δ) ((U j).operator p)) →
    (∀ j < n, 2*Real.pi*(last j).radius ≤ 1 ∧ 4*(α*(last j).radius^2) ≤ 1 ∧
      (last j).width = B*(last j).radius ∧ (last j).width ≤ 8 ∧ 0 < (last j).delta ∧
      screeningScheduleInputReach (Q (j+1))+ε*φ.radius ≤ G*(last j).radius) →
    (∀ j < n, (μ j) {p | screeningEnergy m hm (last j) (raw j) p 0 < 5*(last j).delta} ≤
      ENNReal.ofReal (Real.exp (-(c*L)))) →
    (∀ j ≤ n, ∀ s ∈ Icc (t j) (β j), a j s ≤ A ∧ ‖b j s‖ ≤ M ∧ q j s 3 ≤ ENNReal.ofReal Q₃) →
    (∀ j ≤ n, ∀ s ∈ Ioo (t j) (β j), q j s 1 ≤ ENNReal.ofReal Q₁ ∧
      q j s 2 ≤ ENNReal.ofReal (Q₂+Z j s) ∧ q j s 4 ≤ ENNReal.ofReal Q₄ ∧ Z j s ≤ Z₀+Z₁*Real.exp (-2*s)) →
    (∀ T ∈ Icc 0 S, ordinaryCumulantNorm 3 (r T) (F T 0 0) ≤ I*Real.exp (-2*T)) →
    let τ := (r S)^2
    let I₀ := heatContractionConstant
    let D := Cb*(Q₃+A*M+(1+m)*M^2)
    let B₂ := 2*Q₂+3*(Z₀+Z₁)
    let W₀ := C₃*(Q₄+Q₁*Q₃+Z₀*B₂+(m*τ)*M^2+2*M*D)/2+(n : ℝ)*J₃*L⁻¹^N
    let W₁ := I+C₃*(Z₁*B₂)
    let J := Jm*L⁻¹^N
    let E₀ := C*Z₀+(16*K+2*I₀*m)*τ*M+2*A^2+I₀*D
    let E₁ := C*Z₁
    let R₀ := (H*W₀+8*M*(E₀/2+(n : ℝ)*J)+Kb*(1+m)*τ*M^2)*S+
      H*W₁+2*M*E₁+4*M*‖h n S‖
    let qref (s : ℝ) : ℂ := covarianceClockReference strength L s
    ∀ s ∈ Icc 0 S,
      ‖b₀ (screeningClockPrefixIndex t n s) s-qref s‖ ≤
        (R₀+(n : ℝ)*J+‖b₀ 0 0-qref 0‖)*Real.exp ((2*rgCoefficient*M)*s) := by
  obtain ⟨Cb,hCb,hForcing⟩ := exists_physicalCovarianceClock_forcing_le hα hα'
  obtain ⟨C₃,J₃,L₃,hC₃,hJ₃,hL₃,hThird⟩ := exists_physicalThirdDefectClock_quantitative (P := P)
    hm hδ hα hα' hG hB hc (mul_nonneg (by norm_num) hMcap : 0 ≤ 2*Mcap) N
  obtain ⟨Jm,Lm,hJm,hLm,hJump⟩ := exists_physicalOrdinaryMassPrefixJump_le (P := P) hm hδ hα hG hB hc N
  obtain ⟨C,K,H,Kb,hC,hK,hH,hKb,hRef⟩ := exists_physicalOrdinaryMassClock_reference_stability hα hα'
  refine ⟨Cb,C₃,J₃,Jm,C,K,H,Kb,max L₃ Lm,hCb,hC₃,hJ₃,hJm,hC,hK,hH,hKb,
    hL₃.trans (le_max_left _ _),?_⟩
  intro φ W r₀ ε Bclamp L hr₀ hε hBclamp hL strength counterterm hStrength hCrit n Q t ht h₀ S hS hSL
    A M Q₁ Q₂ Q₃ Q₄ Z₀ Z₁ I hA hM hMlim hQ₁ hQ₂ hQ₃ hQ₄ hZ₀ hZ₁ hI hMref
    r hr hT hθ μ init U raw V Vraw a b b₀ a₀ h q Z F last β
    hHalf hPrefix hRadius hRatio hPost hGeom hRare hBand hArity hInit
    τ I₀ D B₂ W₀ W₁ J E₀ E₁ R₀ qref
  have hL₁ : 1 ≤ L := hL₃.trans ((le_max_left _ _).trans hL)
  have hL₀ : 0 < L := zero_lt_one.trans_le hL₁
  have hLpow : 0 ≤ L⁻¹^N := pow_nonneg (inv_nonneg.mpr hL₀.le) _
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hB₂ : 0 ≤ B₂ := by dsimp only [B₂]; positivity
  have hW₀ : 0 ≤ W₀ := by dsimp only [W₀]; positivity
  have hW₁ : 0 ≤ W₁ := by dsimp only [W₁]; positivity
  have hJ : 0 ≤ J := mul_nonneg hJm hLpow
  have hMon : Monotone r := fun _ _ hab ↦ mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hab) hr₀.le
  have hβ (j : ℕ) (hj : j ≤ n) : β j ≤ S := by
    by_cases h : j=n
    · exact (if_pos h).le
    · exact (if_neg h).le.trans ((ht.monotone (lt_of_le_of_ne hj h)).trans hS)
  have hRad : r S ≤ 1 := by
    change (r S)^2 ≤ 1/2 at hHalf
    nlinarith only [hHalf,sq_nonneg (r S-1)]
  have hLocal (j : ℕ) (hj : j ≤ n) (s : ℝ) (hs : s ∈ Icc (t j) (β j)) {θ : ℝ} (hθ' : 0 < θ) :=
    @hForcing Ω _ P _ φ W m r₀ ε Bclamp δ hm hr₀ hε hBclamp hδ strength counterterm L j (Q j)
      (t j) (β j) ((pow_le_pow_left₀ (hr _).le (hMon (hβ j hj)) _).trans hHalf)
      (hRatio j hj) (hPost j hj) s hs A M Q₃ hA hM hQ₃ (hBand j hj s hs).1 (hBand j hj s hs).2.1
      (hBand j hj s hs).2.2 θ hθ'
  have hB' (j : ℕ) (hj : j ≤ n) (s : ℝ) (hs : s ∈ Icc (t j) (β j)) : ‖b₀ j s‖ ≤ M :=
    (hLocal j hj s hs hθ).2.1
  have hA' (j : ℕ) (hj : j ≤ n) (s : ℝ) (hs : s ∈ Icc (t j) (β j)) : ‖a₀ j s‖ ≤ A := by
    have hMass := physicalArityFullMass_clock_eq_fixedHeat (P := P) hm hr₀ hα hδ hθ init L (Q j)
      (hRatio j hj) (hPost j hj) s hs
    dsimp only [a₀]
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _),← hMass.1]
    exact (hBand j hj s hs).1
  have hThird' := @hThird φ W r₀ ε Bclamp L hr₀ hε hBclamp ((le_max_left _ _).trans hL)
    strength counterterm n Q t ht.monotone S hS h₀
    Q₁ Q₂ Q₃ Q₄ Z₀ Z₁ M D I hQ₁ hQ₂ hQ₃ hQ₄ hZ₀ hZ₁ hM hD hI
    (mul_le_mul_of_nonneg_left hMlim (by norm_num)) hRad hPrefix hRadius hRatio hPost hGeom hRare
    (fun j hj s hs T ↦ (hLocal j hj s hs (hT T)).1)
    (fun j hj s hs ↦ by
      obtain ⟨h1,h2,h4,hZ⟩ := hArity j hj s hs
      have hs' := Ioo_subset_Icc_self hs
      exact ⟨h1,h2,(hBand j hj s hs').2.2,h4,hZ,fun T ↦ (hLocal j hj s hs' (hT T)).2.2.2⟩) hInit
  have hJ' (j : ℕ) (hj : j < n) : ‖b₀ (j+1) (t (j+1))-b₀ j (t (j+1))‖ ≤ J ∧
      ‖h (j+1) (t (j+1))-h j (t (j+1))‖ ≤ J := by
    have hr' : (r (t (j+1)))^2 ≤ (1+δ/2)*(r (t j))^2 := by
      simpa only [β,if_neg hj.ne] using hRatio j hj.le
    exact @hJump φ W r₀ ε Bclamp L hr₀ hε hBclamp ((le_max_right _ _).trans hL) strength counterterm j Q t
      (ht.monotone (Nat.le_succ j)) S ((ht.monotone hj).trans hS) hRad (hPrefix j hj) (hRadius j hj)
      hr' (hPost j hj.le) (hPost (j+1) hj) (hGeom j hj) (hRare j hj)
  have hSmall (j : ℕ) (hj : j ≤ n) (s : ℝ) (hs : s ∈ Ioo (t j) (β j)) :
      ‖a₀ j s‖ ≤ A ∧ ordinaryCumulantNorm 2 (r s) (removeCumulantDiagonal (α*(r s)^2)
        (physicalRelativeCumulant (μ j) (hT s) (fun _ : Fin 2 ↦ Vraw j s) coarseCovarianceOrder)) ≤
          Z₀+Z₁*Real.exp (-2*s) ∧ ordinaryCumulantNorm 3 (r s) (F s j s) ≤ W₀+W₁*Real.exp (-s) ∧
        ‖deriv (b₀ j) s‖ ≤ D := by
    have hs' := Ioo_subset_Icc_self hs
    have hZ := (hArity j hj s hs).2.2.2
    have hZeq : ordinaryCumulantNorm 2 (r s) (removeCumulantDiagonal (α*(r s)^2)
        (physicalRelativeCumulant (μ j) (hT s) (fun _ : Fin 2 ↦ Vraw j s) coarseCovarianceOrder)) = Z j s := by
      unfold Z
      rw [← physicalRelativeCumulant_validEffectivePath (r₀ := r₀) P L (Q j) hm (hT s) init s coarseCovarianceOrder]
      rw [congrArg (α*·) (cutoffTime_eq_clockRadius_sq r₀ s).symm]
    exact ⟨hA' j hj s hs',hZeq.symm ▸ hZ,hThird' j hj s hs',(hLocal j hj s hs' hθ).2.2.1⟩
  have hh := @hRef Ω _ P _ φ W m r₀ ε Bclamp δ _ hm hr₀ hε hBclamp hδ hθ strength counterterm L
    hStrength hCrit hL₀ n Q t ht h₀ S hS hSL A M Z₀ Z₁ W₀ W₁ D J J
    hA hM hZ₀ hZ₁ hW₀ hW₁ hD hJ hJ hMref hHalf hRatio hPost hB' hSmall
    (fun j hj ↦ (hJ' j hj).2) (fun j hj ↦ (hJ' j hj).1)
  exact fun s hs ↦ (hh s hs).2

end FixedMass
