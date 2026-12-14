import FixedMass.PhysicalHigherClockPowerBound

/-! The two higher ordinary arities used in the covariance bootstrap. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass Classical ENNReal

noncomputable section
namespace FixedMass

local instance physicalHigherClockOrdersUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 3200000 in
theorem exists_physicalHigherOrdinaryClock_three_four_bounds {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m δ α A B c : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hα₁ : α ≤ 1 / 4) (hA : 0 ≤ A)
    (hB : 16 ≤ B) (hc : 0 < c)
    (e₃ : Fin 3 × Bool ≃ Fin ((2*3-1)+1)) (e₄ : Fin 4 × Bool ≃ Fin ((2*4-1)+1)) (N : ℕ) :
    ∃ C D L₀ : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ 1 ≤ L₀ ∧
      ∀ (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
        {r₀ ε Bclamp L g Λ I₃ I₄ : ℝ} (hr₀ : 0 < r₀) (hε : 0 < ε) (hBclamp : 0 ≤ Bclamp),
      L₀ ≤ L → 0 ≤ g → g ≤ 1 → 1 ≤ Λ → 0 ≤ I₃ → 0 ≤ I₄ → ∀ (strength counterterm : ℝ) (n : ℕ)
      (Q : (j : ℕ) → Fin j → ScreeningRadius) (t : ℕ → ℝ) (ht : Monotone t) {S : ℝ}, t n ≤ S → (n : ℝ)*D*L⁻¹^N ≤ g^5 →
      let r (s : ℝ) := Real.exp s*r₀
      let hR (s : ℝ) := mul_pos (Real.exp_pos s) hr₀
      let hHeat (s : ℝ) := mul_pos hα (sq_pos_of_pos (hR s))
      let U := clampedScreeningInitial hBclamp strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let U' (j : ℕ) := physicalScreeningValidOnProduct hm U (Q j)
      let F (k : ℕ) (T : ℝ) := physicalOrdinaryScheduleCumulant (r₀ := r₀) P hm (hHeat T) U L (Q 0) k (t 0)
      let q (j : ℕ) (s : ℝ) := physicalArityProfile (physicalScreeningProductLaw P L (Q j))
        (hHeat s) (ordinaryEffectivePath hm r₀ (U' j).operator s) (r s) 8
      let last (j : ℕ) := Q (j+1) (Fin.last j)
      let b (j : ℕ) := if j=n then S else t (j+1)
      r S ≤ 1 →
      (∀ j < n, Q (j+1) ∘ Fin.castSucc = Q j) →
      (∀ j < n, (last j).radius = r (t (j+1))) →
      (∀ j ≤ n, (r (b j))^2 ≤ (1+δ/2)*(r (t j))^2) →
      (∀ j ≤ n, ∀ ω, physicalScreeningGapAt m hm (hR (t j)) (3*δ) ((U' j).operator ω)) →
      (∀ j < n, 2*Real.pi*(last j).radius ≤ 1 ∧ 4*(α*(last j).radius^2) ≤ 1 ∧
        (last j).width = B*(last j).radius ∧ (last j).width ≤ 8 ∧ 0 < (last j).delta ∧
        screeningScheduleInputReach (Q (j+1))+ε*φ.radius ≤ A*(last j).radius) →
      (∀ j < n, (physicalScreeningProductLaw P L (Q j))
        {p | screeningEnergy m hm (last j) (physicalScreeningOnProduct m hm U (Q j)) p 0 < 5*(last j).delta} ≤
        ENNReal.ofReal (Real.exp (-(c*L)))) →
      (∀ j ≤ n, ∀ s ∈ Ioc (t j) (b j), ∀ l, 1 ≤ l → l ≤ 5 → q j s l ≤ ENNReal.ofReal (Λ*g^l)) →
      (∀ T ∈ Icc (t 0) S, aritySpatialScale (r T) 3*endpointAnchoredNorm (r T) 8 (F 3 T) ≤
        ENNReal.ofReal (I₃*(Λ*g)^4) ∧ aritySpatialScale (r T) 4*endpointAnchoredNorm (r T) 8 (F 4 T) ≤
        ENNReal.ofReal (I₄*(Λ*g)^5)) →
      ∀ j ≤ n, ∀ T ∈ Icc (t j) (b j),
        q j T 3 ≤ ENNReal.ofReal ((I₃+C)*Λ^4*g^4) ∧
        q j T 4 ≤ ENNReal.ofReal ((I₄+C)*Λ^5*g^5) := by
  obtain ⟨C₃,D₃,L₃,hC₃,hD₃,hL₃,h₃⟩ := exists_physicalHigherOrdinaryClock_power_bound (P := P)
    hm hδ hα hα₁ hA hB hc (by decide : 3 ≤ 3) e₃ N
  obtain ⟨C₄,D₄,L₄,hC₄,hD₄,hL₄,h₄⟩ := exists_physicalHigherOrdinaryClock_power_bound (P := P)
    hm hδ hα hα₁ hA hB hc (by decide : 3 ≤ 4) e₄ N
  let C := max C₃ C₄+1
  let D := max D₃ D₄
  let L₀ := max L₃ L₄
  have hC : 0 ≤ C := add_nonneg (hC₃.trans (le_max_left _ _)) zero_le_one
  have hD : 0 ≤ D := hD₃.trans (le_max_left _ _)
  have hL₀ : 1 ≤ L₀ := hL₃.trans (le_max_left _ _)
  refine ⟨C,D,L₀,hC,hD,hL₀,?_⟩
  intro φ W r₀ ε Bclamp L g Λ I₃ I₄ hr₀ hε hBclamp hL hg hg₁ hΛ hI₃ hI₄ strength counterterm n Q t ht S hnS
    hBudget r hR hHeat U U' F q last b hr hPre hRad hRatio hPost hGeom hRare hCrude hInit j hj T hT
  have hLpow : 0 ≤ L⁻¹^N := pow_nonneg (inv_nonneg.mpr (zero_le_one.trans (hL₀.trans hL))) _
  have hJ (d : ℝ) (hd : d ≤ D) : (n : ℝ)*d*L⁻¹^N ≤ g^5 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _)) hLpow).trans hBudget
  have hQ₃ := h₃ φ W hr₀ hε hBclamp ((le_max_left _ _).trans hL) hg hΛ hI₃ strength counterterm n Q t ht hnS
    hr hPre hRad hRatio hPost hGeom hRare (fun j hj s hs l hl hl' ↦ hCrude j hj s hs l hl (hl'.trans (by decide)))
    (fun s hs ↦ (hInit s hs).1) j hj T hT
  have hQ₄ := h₄ φ W hr₀ hε hBclamp ((le_max_right _ _).trans hL) hg hΛ hI₄ strength counterterm n Q t ht hnS
    hr hPre hRad hRatio hPost hGeom hRare hCrude (fun s hs ↦ (hInit s hs).2) j hj T hT
  have hOrder {k : ℕ} (hk : k ≤ 5) {I C' d : ℝ} (hC' : C' ≤ max C₃ C₄) (hd : d ≤ D) :
      (I+C')*(Λ*g)^k+(n : ℝ)*d*L⁻¹^N ≤ (I+C)*Λ^k*g^k := by
    have hgk : g^5 ≤ g^k := pow_le_pow_of_le_one hg hg₁ hk
    have hJ' : (n : ℝ)*d*L⁻¹^N ≤ Λ^k*g^k :=
      (hJ d hd).trans (hgk.trans (le_mul_of_one_le_left (pow_nonneg hg _) (one_le_pow₀ hΛ)))
    have hh := add_le_add (mul_le_mul_of_nonneg_right (add_le_add_left hC' I)
      (pow_nonneg (mul_nonneg (zero_le_one.trans hΛ) hg) k)) hJ'
    rw [mul_pow] at hh ⊢
    have hEq : (I+max C₃ C₄)*(Λ^k*g^k)+Λ^k*g^k = (I+C)*Λ^k*g^k := by
      dsimp only [C]
      ring
    exact hh.trans_eq hEq
  exact ⟨hQ₃.trans (ENNReal.ofReal_le_ofReal (hOrder (by decide) (le_max_left _ _) (le_max_left _ _))),
    hQ₄.trans (ENNReal.ofReal_le_ofReal (hOrder (by decide) (le_max_right _ _) (le_max_right _ _)))⟩

end FixedMass
