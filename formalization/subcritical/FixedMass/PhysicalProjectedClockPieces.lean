import FixedMass.PhysicalProjectedClockQuantitative

/-! The projected bounds on all closed physical intervals, including both sides of each screening jump. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass Classical ENNReal Interval

noncomputable section
namespace FixedMass

local instance physicalProjectedClockPiecesUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 3700000 in
theorem exists_physicalProjectedClock_quantitative_on_pieces {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m δ α G B c : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hα' : α ≤ 1 / 4) (hG : 0 ≤ G)
    (hB : 16 ≤ B) (hc : 0 < c) (N : ℕ)
    {A Bmass Smax : ℝ} (hA : 0 ≤ A) (hBmass : 0 ≤ Bmass) (hSmax : 0 ≤ Smax) :
    ∃ C D KΛ J L₀ : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ 1 ≤ KΛ ∧ 0 ≤ J ∧ 1 ≤ L₀ ∧
      ∀ (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
        {r₀ ε Bclamp L : ℝ} (hr₀ : 0 < r₀) (hε : 0 < ε) (hBclamp : 0 ≤ Bclamp),
      L₀ ≤ L → ∀ (strength counterterm : ℝ) (n : ℕ)
      (Q : (j : ℕ) → Fin j → ScreeningRadius) (t : ℕ → ℝ) (ht : Monotone t) (h₀ : t 0 = 0)
      {S : ℝ}, t n ≤ S →
      ∀ {g₀ Λ Dinit : ℝ}, 0 ≤ g₀ → g₀ ≤ 1 → 1 ≤ Λ → 0 ≤ Dinit → Dinit ≤ Λ*g₀^2 → S*g₀^2 ≤ Smax →
      (KΛ*Λ)^2*g₀ ≤ 1 → (n : ℝ)*J*L⁻¹^N ≤ g₀^4 →
      let r (s : ℝ) := Real.exp s*r₀
      let hr (s : ℝ) := mul_pos (Real.exp_pos s) hr₀
      let ht₀ (s : ℝ) := mul_pos hα (cutoffTime_pos hr₀ s)
      let U := clampedScreeningInitial hBclamp strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let μ (j : ℕ) := physicalScreeningProductLaw P L (Q j)
      let U' (j : ℕ) := physicalScreeningValidOnProduct hm U (Q j)
      let V (j : ℕ) := ordinaryEffectivePath hm r₀ (U' j).operator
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
      (∀ j ≤ n, ∀ u ∈ Icc (t j) (b j), q j u 1 ≤ ENNReal.ofReal (Λ*g₀) ∧
        q j u 2 ≤ ENNReal.ofReal (Λ*g₀^2) ∧ q j u 3 ≤ ENNReal.ofReal (Λ*g₀^4)) →
      (∀ T ∈ Icc 0 S, ordinaryCumulantNorm 1 (r T) (removeCumulantDiagonal (α*(r T)^2) (F₁ T)) ≤ Λ*g₀^2 ∧
        ordinaryCumulantNorm 2 (r T) (removeCumulantDiagonal (α*(r T)^2) (F₂ T)) ≤ Dinit*Real.exp (-2*T)) →
      let Γ := KΛ*Λ
      ∀ j ≤ n, ∀ T ∈ Icc (t j) (b j), y j T ≤ C*Γ*g₀^2 ∧
        z j T ≤ Dinit*Real.exp (-2*T)+D*Γ^2*g₀^4 := by
  obtain ⟨C,D,KΛ,J,L₀,hC,hD,hKΛ,hJ,hL₀,hProj⟩ :=
    exists_physicalProjectedClock_quantitative (P := P) hm hδ hα hα' hG hB hc N hA hBmass hSmax
  refine ⟨C,D,KΛ,J,L₀,hC,hD,hKΛ,hJ,hL₀,?_⟩
  intro φ W r₀ ε Bclamp L hr₀ hε hBclamp hL strength counterterm n Q t ht h₀ S hnS g₀ Λ
    Dinit hg hg' hΛ hDinit hDini hScale hSmall hJump
    r hr ht₀ U μ U' V F₁ F₂ a m₂ y z q b Qlast hS hPrefix hRadius hRatio hPost hGeom hRare
    hBand hCoarse hInit Γ j hj T hT
  let β (l : ℕ) := if l=j then T else t (l+1)
  have hβ (l : ℕ) (hl : l ≤ j) : β l ≤ b l := by
    by_cases h : l=j
    · subst l
      exact (if_pos rfl).le.trans hT.2
    · have hNe : l ≠ n := ne_of_lt ((lt_of_le_of_ne hl h).trans_le hj)
      simp only [β,b,if_neg h,if_neg hNe,le_refl]
  have hTS : T ≤ S := hT.2.trans (by
    by_cases h : j=n
    · simp only [b,if_pos h,le_refl]
    · exact (if_neg h).le.trans ((ht (lt_of_le_of_ne hj h)).trans hnS))
  have hT₀ : 0 ≤ T := h₀ ▸ (ht (Nat.zero_le j)).trans hT.1
  have hrM : Monotone r := fun _ _ hab ↦ mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hab) hr₀.le
  have hR' (l : ℕ) (hl : l ≤ j) : (r (β l))^2 ≤ (1+δ/2)*(r (t l))^2 :=
    (pow_le_pow_left₀ (hr _).le (hrM (hβ l hl)) _).trans (hRatio l (hl.trans hj))
  have hJ' : (j:ℝ)*J*L⁻¹^N ≤ g₀^4 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hJ)
      (pow_nonneg (inv_nonneg.mpr (zero_le_one.trans (hL₀.trans hL))) _)).trans hJump
  have hRch (l : ℕ) (hl : l ≤ j) (v : ℝ) (hv : v ∈ Icc (t l) (β l)) : v ∈ Icc (t l) (b l) :=
    ⟨hv.1,hv.2.trans (hβ l hl)⟩
  have hA := hProj φ W hr₀ hε hBclamp hL strength counterterm j Q t ht h₀ hT.1 hg hg' hΛ hDinit hDini
    ((mul_le_mul_of_nonneg_right hTS (sq_nonneg _)).trans hScale) hSmall hJ' ((hrM hTS).trans hS)
    (fun l hl ↦ hPrefix l (hl.trans_le hj)) (fun l hl ↦ hRadius l (hl.trans_le hj)) hR'
    (fun l hl ↦ hPost l (hl.trans hj)) (fun l hl ↦ hGeom l (hl.trans_le hj))
    (fun l hl ↦ hRare l (hl.trans_le hj))
    (fun l hl v hv ↦ hBand l (hl.trans hj) v (hRch l hl v hv))
    (fun l hl v hv ↦ hCoarse l (hl.trans hj) v (hRch l hl v hv))
    (fun R hR ↦ hInit R ⟨hR.1,hR.2.trans hTS⟩) T ⟨hT₀,le_rfl⟩
  have hIdx := screeningClockPrefixIndex_eq_of_mem ht (n := j) (j := j) le_rfl hT.1 (Or.inl rfl)
  change y (screeningClockPrefixIndex t j T) T ≤ C*Γ*g₀^2 ∧
    z (screeningClockPrefixIndex t j T) T ≤ Dinit*Real.exp (-2*T)+D*Γ^2*g₀^4 at hA
  rwa [hIdx] at hA

end FixedMass
