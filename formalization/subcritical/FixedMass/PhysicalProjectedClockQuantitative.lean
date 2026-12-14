import FixedMass.PhysicalProjectedClockBootstrap
import FixedMass.PhysicalArityProfileClockLowComponents
import FixedMass.ProjectedClockRateBounds

/-! Quantitative projected mean and covariance on the true active
prefix, using just the diagonal bands and the crude arity envelopes. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass Classical ENNReal Interval

noncomputable section
namespace FixedMass

local instance physicalProjectedClockQuantitativeUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 3700000 in
theorem exists_physicalProjectedClock_quantitative {Ω : Type} [MeasurableSpace Ω]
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
      let f (s : ℝ) := y (screeningClockPrefixIndex t n s) s
      let g (s : ℝ) := z (screeningClockPrefixIndex t n s) s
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
      ∀ T ∈ Icc 0 S, f T ≤ C*Γ*g₀^2 ∧ g T ≤ Dinit*Real.exp (-2*T)+D*Γ^2*g₀^4 := by
  obtain ⟨C₁,C₂,J₁,J₂,L₀,hC₁,hC₂,hJ₁,hJ₂,hL₀,hFlow⟩ := exists_physicalProjectedClockBootstrap (P := P)
    hm hδ hα hα' hG hB hc N
  obtain ⟨A₁,B₁,P₁,P₂,hA₁,hB₁,hP₁,hP₂,hLow⟩ := exists_physicalArityProfile_clock_lowComponents hα
  let K := 1+A+A₁*A+B₁*Bmass+Smax+C₁+C₂
  let KΛ := 1+C₁+P₁+P₂
  let J := max J₁ J₂
  let C := 64*K^6*Real.exp (30*K^5)
  let D := 1+2*K*(1/2+(K+C)*(7*K^2+1))
  have hK₁ : 1 ≤ K := by
    dsimp only [K]
    linarith only [hA,hBmass,hSmax,hC₁,hC₂,mul_nonneg hA₁ hA,mul_nonneg hB₁ hBmass]
  have hK : 0 ≤ K := zero_le_one.trans hK₁
  have hKΛ : 1 ≤ KΛ := by dsimp only [KΛ]; linarith only [hC₁,hP₁,hP₂]
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hJ : 0 ≤ J := hJ₁.trans (le_max_left _ _)
  refine ⟨C,D,KΛ,J,L₀,hC,hD,hKΛ,hJ,hL₀,?_⟩
  intro φ W r₀ ε Bclamp L hr₀ hε hBclamp hL strength counterterm n Q t ht h₀ S hnS g₀ Λ
    Dinit hg₀ hg₁ hΛ hDinit hDini hScale hSmall hJump
    r hr ht₀ U μ U' V F₁ F₂ a m₂ y z q b Qlast f g hS hPrefix hRadius hRatio hPost hGeom hRare
    hBand hCoarse hInit Γ
  have hΛ₀ : 0 ≤ Λ := zero_le_one.trans hΛ
  have hΓ : Λ ≤ Γ := le_mul_of_one_le_left hΛ₀ hKΛ
  have hΓ₀ : 0 ≤ Γ := hΛ₀.trans hΓ
  have hΓ₁ : 1 ≤ Γ := hΛ.trans hΓ
  have hKΓ : KΛ ≤ Γ := le_mul_of_one_le_right (zero_le_one.trans hKΛ) hΛ
  have hCΓ : C₁ ≤ Γ := (show C₁ ≤ KΛ by dsimp only [KΛ]; linarith only [hP₁,hP₂]).trans hKΓ
  have hP₁Γ : P₁ ≤ KΛ := by dsimp only [KΛ]; linarith only [hC₁,hP₂]
  have hP₂Γ : P₂ ≤ KΛ := by dsimp only [KΛ]; linarith only [hC₁,hP₁]
  have hCsmall : C₁*(Γ*g₀) ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_right hCΓ (mul_nonneg hΓ₀ hg₀)
    calc
      _ ≤ Γ*(Γ*g₀) := hh
      _ = Γ^2*g₀ := by ring
      _ ≤ 1 := hSmall
  have hS₀ : 0 ≤ S := h₀ ▸ (ht (Nat.zero_le n)).trans hnS
  have hLo := @hLow Ω _ P _ φ W m r₀ δ ε Bclamp hm hr₀ hδ hε hBclamp strength counterterm L n Q t S hRatio hPost
  let x := g₀^2
  have hx : 0 ≤ x := sq_nonneg _
  let Y := A*x
  let YA := A₁*(A*x)
  let ZB := B₁*(Bmass*x)
  let Zcr := Γ*x
  let Z₃ := Γ*g₀^4
  let D₀ := Γ*x
  let M := Γ*g₀
  let j₁ := (n : ℝ)*J₁*L⁻¹^N
  let j₂ := (n : ℝ)*J₂*L⁻¹^N
  have hY : 0 ≤ Y := mul_nonneg hA hx
  have hYA : 0 ≤ YA := mul_nonneg hA₁ hY
  have hZB : 0 ≤ ZB := mul_nonneg hB₁ (mul_nonneg hBmass hx)
  have hZcr : 0 ≤ Zcr := mul_nonneg hΓ₀ hx
  have hZ₃ : 0 ≤ Z₃ := mul_nonneg hΓ₀ (pow_nonneg hg₀ _)
  have hD₀ : 0 ≤ D₀ := mul_nonneg hΓ₀ hx
  have hM : 0 ≤ M := mul_nonneg hΓ₀ hg₀
  have hLpow : 0 ≤ L⁻¹^N := pow_nonneg (inv_nonneg.mpr (zero_le_one.trans (hL₀.trans hL))) _
  have hj₁ : 0 ≤ j₁ ∧ j₁ ≤ g₀^4 := ⟨mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hJ₁) hLpow,
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg _)) hLpow).trans hJump⟩
  have hj₂ : 0 ≤ j₂ ∧ j₂ ≤ g₀^4 := ⟨mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hJ₂) hLpow,
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg _)) hLpow).trans hJump⟩
  have hBounds (j : ℕ) (hj : j ≤ n) (u : ℝ) (hu : u ∈ Ioo (t j) (b j)) :
      a j u ≤ Y ∧ q j u 1 ≤ ENNReal.ofReal (YA+y j u) ∧
        q j u 2 ≤ ENNReal.ofReal (min Zcr (ZB+z j u)) ∧ q j u 3 ≤ ENNReal.ofReal Z₃ := by
    have hu' := Ioo_subset_Icc_self hu
    obtain ⟨ha,hb⟩ := hBand j hj u hu'
    obtain ⟨h1,h2,_,_⟩ := hLo j hj u hu'
    obtain ⟨_,h2',h3⟩ := hCoarse j hj u hu'
    refine ⟨ha,h1.trans (ENNReal.ofReal_le_ofReal (add_le_add_right (mul_le_mul_of_nonneg_left ha hA₁) _)),?_,
      h3.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hΓ (pow_nonneg hg₀ _)))⟩
    have hc₁ := h2'.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hΓ hx))
    have hc₂ := h2.trans (ENNReal.ofReal_le_ofReal (add_le_add_right (mul_le_mul_of_nonneg_left hb hB₁) _))
    rcases le_total Zcr (ZB+z j u) with hh | hh
    · simpa only [min_eq_left hh] using hc₁
    · simpa only [min_eq_right hh] using hc₂
  have hMV (T : ℝ) (hTS : T ∈ Icc 0 S) : f T ≤ M ∧ g T ≤ Zcr := by
    let j := screeningClockPrefixIndex t n T
    have hj : j ≤ n := screeningClockPrefixIndex_le t n T
    have hTj : T ∈ Icc (t j) (b j) := screeningClockPrefixIndex_mem_interval (h₀.symm ▸ hTS)
    obtain ⟨_,_,hY',hZ'⟩ := hLo j hj T hTj
    obtain ⟨h1,h2,_⟩ := hCoarse j hj T hTj
    have ha := hY'.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hP₁Γ) h1)
    have hb := hZ'.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hP₂Γ) h2)
    rw [← ENNReal.ofReal_mul (zero_le_one.trans hKΛ),← mul_assoc] at ha hb
    exact ⟨(ENNReal.ofReal_le_ofReal_iff hM).mp ha,(ENNReal.ofReal_le_ofReal_iff hZcr).mp hb⟩
  have hInit' (T : ℝ) (hTS : T ∈ Icc 0 S) :
      ordinaryCumulantNorm 1 (r T) (removeCumulantDiagonal (α*(r T)^2) (F₁ T)) ≤ D₀ ∧
        ordinaryCumulantNorm 2 (r T) (removeCumulantDiagonal (α*(r T)^2) (F₂ T)) ≤ Dinit*Real.exp (-2*T) := by
    have hd := mul_le_mul_of_nonneg_right hΓ hx
    exact ⟨(hInit T hTS).1.trans hd,(hInit T hTS).2⟩
  have hA' : A ≤ K := by dsimp only [K]; linarith only [hBmass,hSmax,hC₁,hC₂,mul_nonneg hA₁ hA,mul_nonneg hB₁ hBmass]
  have hB' : B₁*Bmass ≤ K := by dsimp only [K]; linarith only [hA,hSmax,hC₁,hC₂,mul_nonneg hA₁ hA]
  have hYA' : A₁*A ≤ K := by dsimp only [K]; linarith only [hA,hSmax,hC₁,hC₂,mul_nonneg hB₁ hBmass]
  have hC₁' : C₁ ≤ K := by dsimp only [K]; linarith only [hA,hSmax,hC₂,mul_nonneg hA₁ hA,mul_nonneg hB₁ hBmass]
  have hC₂' : C₂ ≤ K := by dsimp only [K]; linarith only [hA,hSmax,hC₁,mul_nonneg hA₁ hA,mul_nonneg hB₁ hBmass]
  have hSK : Smax ≤ K := by dsimp only [K]; linarith only [hA,hC₁,hC₂,mul_nonneg hA₁ hA,mul_nonneg hB₁ hBmass]
  have hNumerical := projectedClockRate_bounds hK₁ hΓ₁ hg₀ hg₁ hSmall hS₀ (hScale.trans hSK)
    ⟨hY,mul_le_mul_of_nonneg_right hA' hx⟩
    (A₁ := YA) ⟨hYA,(show YA=(A₁*A)*x by dsimp only [YA]; ring).le.trans (mul_le_mul_of_nonneg_right hYA' hx)⟩
    ⟨hZB,(show ZB=(B₁*Bmass)*x by dsimp only [ZB]; ring).le.trans (mul_le_mul_of_nonneg_right hB' hx)⟩
    ⟨hZcr,le_rfl⟩ ⟨hZ₃,le_rfl⟩ ⟨hD₀,le_rfl⟩
    ⟨hDinit,hDini.trans (mul_le_mul_of_nonneg_right hΓ hx)⟩
    hj₁ hj₂ ⟨hC₁,hC₁'⟩ ⟨hC₂,hC₂'⟩ ⟨hM,le_rfl⟩
  have hh := @hFlow φ W r₀ ε Bclamp L hr₀ hε hBclamp hL strength counterterm n Q t ht h₀ S hnS
    Y YA ZB Zcr Z₃ D₀ Dinit M Zcr hY hYA hZB hZcr hZ₃ hD₀ hDinit hCsmall hS
    hPrefix hRadius hRatio hPost hGeom hRare hBounds hInit' hMV
  intro T hTS
  have hh' := hh T hTS
  have hZ := hh'.2
  rw [add_assoc] at hZ
  exact ⟨hh'.1.trans hNumerical.1,hZ.trans (add_le_add_left hNumerical.2 _)⟩

end FixedMass
