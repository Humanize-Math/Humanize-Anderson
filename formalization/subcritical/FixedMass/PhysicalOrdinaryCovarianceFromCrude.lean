import FixedMass.PhysicalOrdinaryHierarchyFromCrude
import FixedMass.PhysicalOrdinaryMassErrorOrders

/-! The covariance comparison after the physical ordinary hierarchy has been improved on the current reached prefix. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass Classical ENNReal Interval

noncomputable section
namespace FixedMass

local instance physicalOrdinaryCovarianceFromCrudeUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 3700000 in
theorem exists_physicalOrdinaryCovariance_from_crude {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m δ α G B c : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hα' : α ≤ 1 / 4) (hG : 0 ≤ G)
    (hB : 16 ≤ B) (hc : 0 < c)
    {A Bmass Smax I₃ I₄ Ierr : ℝ} (hA : 0 ≤ A) (hBmass : 0 ≤ Bmass) (hSmax : 0 ≤ Smax)
    (hIerr : 0 ≤ Ierr)
    (hI₃ : 0 ≤ I₃) (hI₄ : 0 ≤ I₄)
    (e₃ : Fin 3 × Bool ≃ Fin ((2*3-1)+1)) (e₄ : Fin 4 × Bool ≃ Fin ((2*4-1)+1)) :
    ∃ D KΛ J L₀ : ℝ, 0 ≤ D ∧ 1 ≤ KΛ ∧ 1 ≤ J ∧ 1 ≤ L₀ ∧
      ∀ (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
        {r₀ ε Bclamp L : ℝ} (hr₀ : 0 < r₀) (hε : 0 < ε) (hBclamp : 0 ≤ Bclamp),
      L₀ ≤ L → ∀ (strength counterterm : ℝ), 0 < strength → strength < lambdaCritical → ∀ (n : ℕ)
      (Q : (j : ℕ) → Fin j → ScreeningRadius) (t : ℕ → ℝ) (ht : StrictMono t) (h₀ : t 0 = 0)
      {S : ℝ}, t n ≤ S → S ≤ L →
      ∀ {g₀ Λ Dinit : ℝ}, 0 ≤ g₀ → g₀ ≤ 1 → 1 ≤ Λ → 0 ≤ Dinit → Dinit ≤ Λ*g₀^2 → S*g₀^2 ≤ Smax →
      (KΛ*Λ^5)^2*g₀ ≤ 1 → (n : ℝ)*J*L⁻¹^6 ≤ g₀^5 →
      (n : ℝ)*L⁻¹^6 ≤ L^(-3:ℝ) → (strength^2/L)/discriminant strength ≤ Bmass*g₀^2 →
      let r (s : ℝ) := Real.exp s*r₀
      let hr (s : ℝ) := mul_pos (Real.exp_pos s) hr₀
      let ht₀ (s : ℝ) := mul_pos hα (cutoffTime_pos hr₀ s)
      let U := clampedScreeningInitial hBclamp strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let μ (j : ℕ) := physicalScreeningProductLaw P L (Q j)
      let U' (j : ℕ) := physicalScreeningValidOnProduct hm U (Q j)
      let V (j : ℕ) := ordinaryEffectivePath hm r₀ (U' j).operator
      let F (k : ℕ) (T : ℝ) := physicalOrdinaryScheduleCumulant (r₀ := r₀)
        P hm (mul_pos hα (sq_pos_of_pos (hr T))) U L (Q 0) k (t 0)
      let F₁ (T : ℝ) (z : Fin 1 → UnitTorus) := physicalOrdinaryScheduleCumulant (r₀ := r₀)
        P hm (mul_pos hα (sq_pos_of_pos (hr T))) U L (Q 0) 1 0 (Fin.cons 0 z ∘ physicalMeanEndpointOrder)
      let F₂ (T : ℝ) (z : Fin 3 → UnitTorus) := physicalOrdinaryScheduleCumulant (r₀ := r₀)
        P hm (mul_pos hα (sq_pos_of_pos (hr T))) U L (Q 0) 2 0 (Fin.cons 0 z ∘ coarseCovarianceOrder)
      let a (j : ℕ) (s : ℝ) := (r s)^2*‖physicalArityFullMass (μ j) (ht₀ s) (V j s) 1‖
      let m₂ (j : ℕ) (s : ℝ) := physicalArityFullMass (μ j) (ht₀ s) (V j s) 2
      let z (j : ℕ) (s : ℝ) := ordinaryCumulantNorm 2 (r s) (removeCumulantDiagonal (α*cutoffTime r₀ s)
        (physicalRelativeCumulant (μ j) (ht₀ s) (fun _ : Fin 2 ↦ V j s) coarseCovarianceOrder))
      let raw (j : ℕ) := physicalScreeningOnProduct m hm U (Q j)
      let hθ := mul_pos hα (sq_pos_of_pos (hr S))
      let b₀ (j : ℕ) (s : ℝ) := physicalArityFullMass (μ j) hθ (ordinaryEffectivePath hm r₀ (raw j).operator s) 2
      let F₃ (T : ℝ) (j : ℕ) := physicalThirdDefectAtHeat (μ j) (r₀ := r₀) hm (ht₀ T) (raw j).operator
      let q (j : ℕ) (s : ℝ) := physicalArityProfile (μ j) (ht₀ s) (V j s) (r s) 8
      let b (j : ℕ) := if j=n then S else t (j+1)
      let Qlast (j : ℕ) := Q (j+1) (Fin.last j)
      (r S)^2 ≤ 1/2 →
      (∀ j < n, Q (j+1) ∘ Fin.castSucc = Q j) →
      (∀ j < n, (Qlast j).radius = r (t (j+1))) →
      (∀ j ≤ n, (r (b j))^2 ≤ (1+δ/2)*(r (t j))^2) →
      (∀ j ≤ n, ∀ ω, physicalScreeningGapAt m hm (hr (t j)) (3*δ) ((U' j).operator ω)) →
      (∀ j < n, 2*Real.pi*(Qlast j).radius ≤ 1 ∧ 4*(α*(Qlast j).radius^2) ≤ 1 ∧
        (Qlast j).width = B*(Qlast j).radius ∧ (Qlast j).width ≤ 8 ∧ 0 < (Qlast j).delta ∧
        screeningScheduleInputReach (Q (j+1))+ε*φ.radius ≤ G*(Qlast j).radius) →
      (∀ j < n, (μ j) {p | screeningEnergy m hm (Qlast j) (physicalScreeningOnProduct m hm U (Q j)) p 0 <
        5*(Qlast j).delta} ≤ ENNReal.ofReal (Real.exp (-(c*L)))) →
      (∀ j ≤ n, ∀ u ∈ Icc (t j) (b j), a j u ≤ A*g₀^2 ∧ ‖m₂ j u‖ ≤ Bmass*g₀^2) →
      (∀ j ≤ n, ∀ u ∈ Icc (t j) (b j), ∀ k, 1 ≤ k → k ≤ 5 → q j u k ≤ ENNReal.ofReal (Λ*g₀^k)) →
      (∀ T ∈ Icc 0 S, let R := r T
        aritySpatialScale R 3*endpointAnchoredNorm R 8 (F 3 T) ≤ ENNReal.ofReal (I₃*(Λ*g₀)^4) ∧
        aritySpatialScale R 4*endpointAnchoredNorm R 8 (F 4 T) ≤ ENNReal.ofReal (I₄*(Λ*g₀)^5)) →
      (∀ T ∈ Icc 0 S, ordinaryCumulantNorm 1 (r T) (removeCumulantDiagonal (α*(r T)^2) (F₁ T)) ≤ Λ*g₀^2 ∧
        ordinaryCumulantNorm 2 (r T) (removeCumulantDiagonal (α*(r T)^2) (F₂ T)) ≤ Dinit*Real.exp (-2*T)) →
      (∀ T ∈ Icc 0 S, ordinaryCumulantNorm 3 (r T) (F₃ T 0 0) ≤ Ierr*Λ*g₀^4*Real.exp (-2*T)) →
      ‖b₀ 0 0-(covarianceClockReference strength L 0 : ℂ)‖ ≤ Ierr*Λ*g₀^3 →
      let Γ := KΛ*Λ^5
      ∀ s ∈ Icc 0 S,
        ‖b₀ (screeningClockPrefixIndex t n s) s-(covarianceClockReference strength L s : ℂ)‖ ≤
          D*(Γ^2*(L*g₀^5+g₀^4+g₀^3)+L*g₀^4*(r S)^2+L^(-3:ℝ))*
            Real.exp ((2*rgCoefficient*(Bmass*g₀^2))*s) := by
  obtain ⟨C,D,KΛ,J,L₀,hC,hD,hKΛ,hJ,hL₀,hHierarchy⟩ := exists_physicalOrdinaryHierarchy_from_crude
    (P := P) hm hδ hα hα' hG hB hc 6 hA hBmass hSmax hI₃ hI₄ e₃ e₄
  obtain ⟨C₁,C₂,J₁,J₂,hC₁,hC₂,hJ₁,hJ₂,hLow⟩ := exists_physicalArityProfile_clock_lowComponents hα
  let C₀ := 1+A+Bmass+C₂*Bmass+D+Ierr
  have hC₀ : 1 ≤ C₀ := by dsimp only [C₀]; linarith only [hA,hBmass,mul_nonneg hC₂ hBmass,hD,hIerr]
  obtain ⟨E,L₁,hE,hL₁,hErr⟩ := exists_physicalOrdinaryMassClock_error_of_arity_orders
    (P := P) hm hδ hα hα' hG hB hc hBmass hC₀
  let J' := max J 1
  let L' := max L₀ L₁
  refine ⟨E,KΛ,J',L',hE,hKΛ,le_max_right _ _,hL₀.trans (le_max_left _ _),?_⟩
  intro φ W r₀ ε Bclamp L hr₀ hε hBclamp hL strength counterterm hStrength hCrit n Q t ht h₀
    S hS hSL g₀ Λ Dinit hg hg₁ hΛ hDinit hDini hScale hSmall hDrop hDrop' hBinit
    r hr ht₀ U μ U' V F F₁ F₂ a m₂ z raw hθ b₀ F₃ q b Qlast hR
    hPrefix hRadius hRatio hPost hGeom hRare hBand hCrude hInitHigh hInit hIerr₀ hInitB Γ
  have hΓ : 1 ≤ Γ := one_le_mul_of_one_le_of_one_le hKΛ (one_le_pow₀ hΛ)
  have hΓ₀ : 0 ≤ Γ := zero_le_one.trans hΓ
  have hΓ' : Λ ≤ Γ :=
    ((pow_one Λ).symm.le.trans (pow_le_pow_right₀ hΛ (by decide : (1:ℕ) ≤ 5))).trans
      (le_mul_of_one_le_left (pow_nonneg (zero_le_one.trans hΛ) _) hKΛ)
  have hΓg : Γ*g₀ ≤ 1 :=
    (mul_le_mul_of_nonneg_right ((pow_one Γ).symm.le.trans (pow_le_pow_right₀ hΓ (by decide : (1:ℕ) ≤ 2))) hg).trans hSmall
  have hg2 : g₀^2 ≤ 1 := pow_le_one₀ hg hg₁
  have hL₀' := hL₀.trans ((le_max_left _ _).trans hL)
  have hL₁' := hL₁.trans ((le_max_right _ _).trans hL)
  have hS₀ : 0 ≤ S := h₀ ▸ (ht.monotone (Nat.zero_le n)).trans hS
  have hDrop₀ : (n : ℝ)*J*L⁻¹^6 ≤ g₀^5 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg _))
      (pow_nonneg (inv_nonneg.mpr (zero_le_one.trans hL₀')) _)).trans hDrop
  have hDrop₁ : (n : ℝ)*L⁻¹^6 ≤ g₀^5 := by
    have hh := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right J 1) (Nat.cast_nonneg _))
      (pow_nonneg (inv_nonneg.mpr (zero_le_one.trans hL₀')) _)).trans hDrop
    simpa only [mul_one] using hh
  have hRS : r S ≤ 1 := by nlinarith only [hR,sq_nonneg (r S-1)]
  have hP := @hHierarchy φ W r₀ ε Bclamp L hr₀ hε hBclamp ((le_max_left _ _).trans hL) strength counterterm n Q t
    ht.monotone h₀ S hS g₀ Λ Dinit hg hg₁ hΛ hDinit hDini hScale hSmall hDrop₀
    hRS hPrefix hRadius hRatio hPost hGeom hRare hBand hCrude hInitHigh hInit
  have hLo := @hLow Ω _ P _ φ W m r₀ δ ε Bclamp hm hr₀ hδ hε hBclamp strength counterterm L n Q t S hRatio hPost
  have hC₀' := zero_le_one.trans hC₀
  have hAC : A ≤ C₀ := by dsimp only [C₀]; linarith only [hBmass,mul_nonneg hC₂ hBmass,hD,hIerr]
  have hBC : Bmass ≤ C₀ := by dsimp only [C₀]; linarith only [hA,mul_nonneg hC₂ hBmass,hD,hIerr]
  have hQ₂ : C₂*Bmass ≤ C₀ := by dsimp only [C₀]; linarith only [hA,hBmass,hD,hIerr]
  have hDC : D ≤ C₀ := by dsimp only [C₀]; linarith only [hA,hBmass,mul_nonneg hC₂ hBmass,hIerr]
  have hIC : Ierr ≤ C₀ := by dsimp only [C₀]; linarith only [hA,hBmass,mul_nonneg hC₂ hBmass,hD]
  have hCase (j : ℕ) (hj : j ≤ n) (u : ℝ) (hu : u ∈ Icc (t j) (b j)) :
      a j u ≤ A*g₀^2 ∧ ‖m₂ j u‖ ≤ Bmass*g₀^2 ∧ q j u 3 ≤ ENNReal.ofReal (Γ*g₀^4) :=
    ⟨(hBand j hj u hu).1,(hBand j hj u hu).2,(hP j hj u hu).2.1⟩
  have hCase' (j : ℕ) (hj : j ≤ n) (u : ℝ) (hu : u ∈ Ioo (t j) (b j)) :
      q j u 1 ≤ ENNReal.ofReal (Γ*g₀) ∧ q j u 2 ≤ ENNReal.ofReal ((C₂*Bmass)*g₀^2+z j u) ∧
      q j u 4 ≤ ENNReal.ofReal (Γ*g₀^5) ∧ z j u ≤ D*Γ^2*g₀^4+Dinit*Real.exp (-2*u) := by
    have hu' := Ioo_subset_Icc_self hu
    obtain ⟨h₁,_,h₄,_,hZ⟩ := hP j hj u hu'
    have hQ := (hLo j hj u hu').2.1
    have hB := (hBand j hj u hu').2
    exact ⟨h₁,hQ.trans (ENNReal.ofReal_le_ofReal (add_le_add_right
      ((mul_le_mul_of_nonneg_left hB hC₂).trans_eq (by ring)) _)),h₄,hZ.trans_eq (add_comm _ _)⟩
  have hZ' : Dinit ≤ C₀*Γ*g₀^2 :=
    hDini.trans ((mul_le_mul_of_nonneg_right (hΓ'.trans (le_mul_of_one_le_left hΓ₀ hC₀))
      (sq_nonneg _)).trans_eq (by ring))
  have hInitBound : Ierr*Λ*g₀^4 ≤ C₀*Γ*g₀^4 :=
    mul_le_mul_of_nonneg_right (mul_le_mul hIC hΓ' (zero_le_one.trans hΛ) hC₀') (pow_nonneg hg _)
  have hInitB' : ‖b₀ 0 0-(covarianceClockReference strength L 0 : ℂ)‖ ≤ C₀*Γ*g₀^3 :=
    hInitB.trans (mul_le_mul_of_nonneg_right (mul_le_mul hIC hΓ' (zero_le_one.trans hΛ) hC₀')
      (pow_nonneg hg _))
  exact @hErr φ W r₀ ε Bclamp L hr₀ hε hBclamp ((le_max_right _ _).trans hL)
    strength counterterm hStrength hCrit n Q t ht h₀ S hS hSL
    (A*g₀^2) (Bmass*g₀^2) (Γ*g₀) ((C₂*Bmass)*g₀^2) (Γ*g₀^4) (Γ*g₀^5)
    (D*Γ^2*g₀^4) Dinit (Ierr*Λ*g₀^4) (by positivity) (by positivity)
    (mul_le_of_le_one_right hBmass hg2) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) hDinit (by positivity) hBinit hR hPrefix hRadius hRatio hPost hGeom hRare hCase hCase' hIerr₀
    g₀ Γ hg hg₁ hΓ hΓg (mul_le_mul_of_nonneg_right hAC (sq_nonneg _))
    (mul_le_mul_of_nonneg_right hBC (sq_nonneg _))
    ((le_mul_of_one_le_left (mul_nonneg hΓ₀ hg) hC₀).trans_eq (mul_assoc _ _ _).symm)
    (mul_le_mul_of_nonneg_right hQ₂ (sq_nonneg _))
    ((le_mul_of_one_le_left (mul_nonneg hΓ₀ (pow_nonneg hg 4)) hC₀).trans_eq (mul_assoc _ _ _).symm)
    ((le_mul_of_one_le_left (mul_nonneg hΓ₀ (pow_nonneg hg 5)) hC₀).trans_eq (mul_assoc _ _ _).symm)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDC (sq_nonneg Γ)) (pow_nonneg hg 4))
    hZ' hInitBound hDrop₁ hDrop' hInitB'

end FixedMass
