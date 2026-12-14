import FixedMass.PhysicalProjectedClockPieces
import FixedMass.PhysicalHigherClockOrders

/-! The improved physical ordinary hierarchy on a reached prefix, from the crude arities and the diagonal bands. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass Classical ENNReal Interval

noncomputable section
namespace FixedMass

local instance physicalOrdinaryHierarchyFromCrudeUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 3700000 in
theorem exists_physicalOrdinaryHierarchy_from_crude {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m δ α G B c : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hα' : α ≤ 1 / 4) (hG : 0 ≤ G)
    (hB : 16 ≤ B) (hc : 0 < c) (N : ℕ)
    {A Bmass Smax I₃ I₄ : ℝ} (hA : 0 ≤ A) (hBmass : 0 ≤ Bmass) (hSmax : 0 ≤ Smax)
    (hI₃ : 0 ≤ I₃) (hI₄ : 0 ≤ I₄)
    (e₃ : Fin 3 × Bool ≃ Fin ((2*3-1)+1)) (e₄ : Fin 4 × Bool ≃ Fin ((2*4-1)+1)) :
    ∃ C D KΛ J L₀ : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ 1 ≤ KΛ ∧ 0 ≤ J ∧ 1 ≤ L₀ ∧
      ∀ (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
        {r₀ ε Bclamp L : ℝ} (hr₀ : 0 < r₀) (hε : 0 < ε) (hBclamp : 0 ≤ Bclamp),
      L₀ ≤ L → ∀ (strength counterterm : ℝ) (n : ℕ)
      (Q : (j : ℕ) → Fin j → ScreeningRadius) (t : ℕ → ℝ) (ht : Monotone t) (h₀ : t 0 = 0)
      {S : ℝ}, t n ≤ S →
      ∀ {g₀ Λ Dinit : ℝ}, 0 ≤ g₀ → g₀ ≤ 1 → 1 ≤ Λ → 0 ≤ Dinit → Dinit ≤ Λ*g₀^2 → S*g₀^2 ≤ Smax →
      (KΛ*Λ^5)^2*g₀ ≤ 1 → (n : ℝ)*J*L⁻¹^N ≤ g₀^5 →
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
      let y (j : ℕ) (s : ℝ) := ordinaryCumulantNorm 1 (r s) (removeCumulantDiagonal (α*cutoffTime r₀ s)
        (physicalRelativeCumulant (μ j) (ht₀ s) (fun _ : Fin 1 ↦ V j s) physicalMeanEndpointOrder))
      let z (j : ℕ) (s : ℝ) := ordinaryCumulantNorm 2 (r s) (removeCumulantDiagonal (α*cutoffTime r₀ s)
        (physicalRelativeCumulant (μ j) (ht₀ s) (fun _ : Fin 2 ↦ V j s) coarseCovarianceOrder))
      let q (j : ℕ) (s : ℝ) := physicalArityProfile (μ j) (ht₀ s) (V j s) (r s) 8
      let b (j : ℕ) := if j=n then S else t (j+1)
      let Qlast (j : ℕ) := Q (j+1) (Fin.last j)
      r S ≤ 1 →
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
      let Γ := KΛ*Λ^5
      ∀ j ≤ n, ∀ T ∈ Icc (t j) (b j),
        q j T 1 ≤ ENNReal.ofReal (Γ*g₀) ∧
        q j T 3 ≤ ENNReal.ofReal (Γ*g₀^4) ∧ q j T 4 ≤ ENNReal.ofReal (Γ*g₀^5) ∧
        y j T ≤ C*Γ*g₀^2 ∧ z j T ≤ Dinit*Real.exp (-2*T)+D*Γ^2*g₀^4 := by
  obtain ⟨C,D,E,J₀,L₀,hC,hD,hE,hJ₀,hL₀,hFlow⟩ := exists_physicalProjectedClock_quantitative_on_pieces
    (P := P) hm hδ hα hα' hG hB hc N hA hBmass hSmax
  obtain ⟨C',J₁,L₁,hC',hJ₁,hL₁,hHigher⟩ := exists_physicalHigherOrdinaryClock_three_four_bounds
    (P := P) hm hδ hα hα' hG hB hc e₃ e₄ N
  let A' := 1+I₃+I₄+C'
  let KΛ := E*A'
  let J := max J₀ J₁
  let L' := max L₀ L₁
  have hA' : 1 ≤ A' := by dsimp only [A']; linarith only [hI₃,hI₄,hC']
  have hKΛ : 1 ≤ KΛ := one_le_mul_of_one_le_of_one_le hE hA'
  refine ⟨C,D,KΛ,J,L',hC,hD,hKΛ,hJ₀.trans (le_max_left _ _),hL₀.trans (le_max_left _ _),?_⟩
  intro φ W r₀ ε Bclamp L hr₀ hε hBclamp hL strength counterterm n Q t ht h₀ S hS g₀ Λ Dinit
    hg hg₁ hΛ hDinit hDini hScale hSmall hDrop r hr ht₀ U μ U' V F F₁ F₂ a m₂ y z q b Qlast
    hR hPrefix hRadius hRatio hPost hGeom hRare hBand hCrude hInitHigh hInit Γ
  let Λ' := A'*Λ^5
  have hΛ' : 1 ≤ Λ' := one_le_mul_of_one_le_of_one_le hA' (one_le_pow₀ hΛ)
  have hΓ : Λ' ≤ Γ := by
    change A'*Λ^5 ≤ E*A'*Λ^5
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (zero_le_one.trans hA') hE)
      (pow_nonneg (zero_le_one.trans hΛ) _)
  have hZ₀ : 0 ≤ L⁻¹^N := pow_nonneg (inv_nonneg.mpr (zero_le_one.trans
    ((hL₀.trans (le_max_left _ _)).trans hL))) _
  have hDrop₀ : (n : ℝ)*J₀*L⁻¹^N ≤ g₀^4 :=
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left J₀ J₁) (Nat.cast_nonneg _))
      hZ₀).trans hDrop).trans (pow_le_pow_of_le_one hg hg₁ (by decide))
  have hDrop₁ : (n : ℝ)*J₁*L⁻¹^N ≤ g₀^5 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right J₀ J₁) (Nat.cast_nonneg _)) hZ₀).trans hDrop
  have hUpper (k : ℕ) (hk : k ≤ 5) : Λ^k ≤ Λ' :=
    (pow_le_pow_right₀ hΛ hk).trans (le_mul_of_one_le_left (pow_nonneg (zero_le_one.trans hΛ) _) hA')
  have hΛle : Λ ≤ Λ' := by simpa only [pow_one] using hUpper 1 (by decide)
  have hκ (A : ℝ) (hA₀ : 0 ≤ A) (hA₁ : A ≤ A') (k : ℕ) (hk : k ≤ 5) : A*Λ^k ≤ Λ' :=
    mul_le_mul hA₁ (pow_le_pow_right₀ hΛ hk) (pow_nonneg (zero_le_one.trans hΛ) _) (zero_le_one.trans hA')
  have hIneq : E*Λ' = Γ := by dsimp only [Γ,KΛ,Λ']; ring
  let ht' (u : ℝ) := mul_pos hα (sq_pos_of_pos (hr u))
  let q' (j : ℕ) (u : ℝ) (k : ℕ) := physicalArityProfile (μ j) (ht' u) (V j u) (r u) 8 k
  have hQ (j : ℕ) (u : ℝ) (k : ℕ) : q j u k = q' j u k := by
    have hTime : cutoffTime r₀ u = (r u)^2 := cutoffTime_eq_clockRadius_sq r₀ u
    unfold q q' physicalArityProfile
    rw [physicalHeatCumulant_eq_of_time_eq _ (ht₀ u) (ht' u) (congrArg (α*·) hTime)]
  have hCrude' (j : ℕ) (hj : j ≤ n) (u : ℝ) (hu : u ∈ Ioc (t j) (b j))
      (k : ℕ) (hk : 1 ≤ k) (h5 : k ≤ 5) : q' j u k ≤ ENNReal.ofReal (Λ*g₀^k) := by
    rw [← hQ j u k]
    exact hCrude j hj u ⟨hu.1.le,hu.2⟩ k hk h5
  have hHigh := @hHigher φ W r₀ ε Bclamp L g₀ Λ I₃ I₄ hr₀ hε hBclamp ((le_max_right _ _).trans hL) hg hg₁ hΛ hI₃ hI₄
    strength counterterm n Q t ht S hS hDrop₁ hR hPrefix hRadius hRatio hPost hGeom hRare
    hCrude' (fun T hT ↦ hInitHigh T (h₀ ▸ hT))
  have hImproved (j : ℕ) (hj : j ≤ n) (u : ℝ) (hu : u ∈ Icc (t j) (b j)) :
      q j u 1 ≤ ENNReal.ofReal (Λ'*g₀) ∧ q j u 2 ≤ ENNReal.ofReal (Λ'*g₀^2) ∧
        q j u 3 ≤ ENNReal.ofReal (Λ'*g₀^4) ∧ q j u 4 ≤ ENNReal.ofReal (Λ'*g₀^5) := by
    have hu1 := hCrude j hj u hu 1 le_rfl (by decide)
    have hu2 := hCrude j hj u hu 2 (by decide) (by decide)
    have hu34 := hHigh j hj u hu
    change q' j u 3 ≤ ENNReal.ofReal ((I₃+C')*Λ^4*g₀^4) ∧
      q' j u 4 ≤ ENNReal.ofReal ((I₄+C')*Λ^5*g₀^5) at hu34
    rw [← hQ j u 3,← hQ j u 4] at hu34
    have hI₃' : I₃+C' ≤ A' := by dsimp only [A']; linarith only [hI₄]
    have hI₄' : I₄+C' ≤ A' := by dsimp only [A']; linarith only [hI₃]
    refine ⟨?_,?_,?_,?_⟩
    · rw [pow_one] at hu1
      exact hu1.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hΛle hg))
    · exact hu2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hΛle (sq_nonneg _)))
    · exact hu34.1.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (hκ _ (add_nonneg hI₃ hC') hI₃' 4 (by decide)) (pow_nonneg hg _)))
    · exact hu34.2.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (hκ _ (add_nonneg hI₄ hC') hI₄' 5 le_rfl) (pow_nonneg hg _)))
  have hProjected := @hFlow φ W r₀ ε Bclamp L hr₀ hε hBclamp ((le_max_left _ _).trans hL) strength counterterm n Q t ht h₀ S hS
    g₀ Λ' Dinit
    hg hg₁ hΛ' hDinit (hDini.trans (mul_le_mul_of_nonneg_right hΛle (sq_nonneg _))) hScale
    (hIneq.symm ▸ hSmall) hDrop₀ hR hPrefix hRadius hRatio hPost hGeom hRare hBand
    (fun j hj u hu ↦ let k := hImproved j hj u hu; ⟨k.1,k.2.1,k.2.2.1⟩)
    (fun T hT ↦ ⟨(hInit T hT).1.trans (mul_le_mul_of_nonneg_right hΛle (sq_nonneg _)),(hInit T hT).2⟩)
  intro j hj T hT
  have h₁ := hImproved j hj T hT
  have h₂ := hProjected j hj T hT
  change y j T ≤ C*(E*Λ')*g₀^2 ∧ z j T ≤ Dinit*Real.exp (-2*T)+D*(E*Λ')^2*g₀^4 at h₂
  rw [hIneq] at h₂
  exact ⟨h₁.1.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hΓ hg)),
    h₁.2.2.1.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hΓ (pow_nonneg hg _))),
    h₁.2.2.2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hΓ (pow_nonneg hg _))),h₂⟩

end FixedMass
