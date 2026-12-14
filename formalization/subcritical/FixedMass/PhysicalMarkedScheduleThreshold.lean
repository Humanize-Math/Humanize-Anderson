import FixedMass.PhysicalMarkedPointBudget

/-! Fixed moments of the marked point on the actual schedule at the
threshold used for the marked cumulant hierarchy. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass ENNReal

noncomputable section
namespace FixedMass

set_option maxHeartbeats 3200000 in
theorem UnitTorusMollifier.exists_eLpNorm_physicalMarkedSchedulePoint_threshold
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (φ : UnitTorusMollifier)
    {m δ α c A z₁ T₀ B d u₀ strength D : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1/4)
    (hα : 0 < α) (hα' : 2*α < 1) (hc : 0 < c) (hA : 1 ≤ A) (hz₁ : 0 < z₁)
    (hT₀ : 0 ≤ T₀) (hB : 16 ≤ B) (hd : 0 < d) (hu₀ : 0 < u₀)
    (hStr : 0 < strength) (hD : 0 ≤ D) (k p : ℕ) (hp : 0 < p) :
    ∃ C L₀ : ℝ, 0 ≤ C ∧ 1 ≤ L₀ ∧
      ∀ (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) {n : ℕ} (q : Fin n → ScreeningRadius)
      (a : Fin (n+1) → ℝ) (ha : Monotone a) {T L Binit ε counterterm : ℝ}
      (hBi : 0 ≤ Binit) (hε : 0 < ε), a 0 = 0 → a (Fin.last n) ≤ T →
      L₀ ≤ L → roughThreshold strength L k ≤ z₁ → ε < 1 → ε*(2*(φ.radius+3)) < 1 →
      Binit*u₀^2 ≤ 1/8 → |counterterm| * (u₀*ε)^2 ≤ 1/8 →
      let r₀ := u₀*ε
      let r := r₀*Real.exp T
      let z₀ := roughThreshold strength L k
      let β := coupling strength ε+r₀^2*|counterterm|
      β ≤ D*(strength*L^(-1/2:ℝ)) → (n:ℝ) ≤ D*L →
      r ≤ 1/2 → 2*Real.pi*r ≤ 1 → 4*(α*r^2) ≤ 1 →
      (∀ i : Fin n, (q i).radius = r₀*Real.exp (a i.succ) ∧ (q i).width = B*(q i).radius ∧
        (q i).width ≤ 8 ∧ 0 < (q i).delta) →
      let U := clampedScreeningInitial hBi strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let μ := physicalScreeningProductLaw P L q
      let Q (i : Fin (n+1)) := q ∘ Fin.castLE (Nat.le_of_lt_succ i.isLt)
      let U' (i : Fin (n+1)) := physicalScreeningOnProduct m hm U (Q i)
      let μ' (i : Fin (n+1)) := physicalScreeningProductLaw P L (Q i)
      let e := markedScheduleIntervalEnd a T
      (∀ i, e i-a i ≤ Real.log (4/3)) →
      (∀ i, screeningScheduleInputReach (Q i)+ε*φ.radius ≤ T₀*(r₀*Real.exp (a i))) →
      (∀ i, ∀ᵐ ω ∂μ' i, ∀ s ∈ Icc (a i) (e i), physicalScreeningGapAt m hm
        (mul_pos (mul_pos hu₀ hε) (Real.exp_pos s)) δ ((U' i).operator ω)) →
      (∀ i, ∀ s ∈ Ioc (a i) (e i), ∀ (x : UnitTorus) (z : ℝ), z ∈ Icc z₀ z₁ →
        (μ' i) (physicalRoughKernelGood (mul_pos hα (sq_pos_of_pos (mul_pos (mul_pos hu₀ hε) (Real.exp_pos s))))
          (r₀*Real.exp s) z (ordinaryEffectivePath hm r₀ (U' i).operator s) x)ᶜ ≤
          ENNReal.ofReal (A*Real.exp (-(c*L*z^2)))) →
      (∀ (i : Fin n) x, (μ' i.castSucc)
        {ω | screeningEnergy m hm (q i) (U' i.castSucc) ω x < 5*(q i).delta} ≤
          ENNReal.ofReal (Real.exp (-(d*L)))) →
      let hr := mul_pos (mul_pos hu₀ hε) (Real.exp_pos T)
      let ht := mul_pos hα (sq_pos_of_pos hr)
      let J := effectiveMarked (cutoffGreen m (r^2) hm (pow_pos hr 2)) ∘ (physicalScreeningOnProduct m hm U q).operator
      ∀ y : UnitTorus, eLpNorm (centeredKernelStatistic μ
        (fun ω => r^4*(physicalHeatSmoothedKernel ht (J ω) (0,y)).re)) p μ ≤
          ENNReal.ofReal (C*roughThreshold strength L (k+4)) := by
  obtain ⟨C,hC,hMoment⟩ := φ.exists_eLpNorm_physicalMarkedSchedulePoint_centered (P := P)
    hm hδ hδsmall hα hα' hc hA hz₁ hT₀ hB hd hu₀
  obtain ⟨E,hE,hEventually⟩ := eventually_physicalMarkedPointBudget_le_threshold hStr hd hD k p hp
  obtain ⟨M,hM⟩ := eventually_atTop.mp hEventually
  let L₀ := max 1 M
  refine ⟨C*E,L₀,mul_nonneg hC hE,le_max_left _ _,?_⟩
  intro W n q a ha T L Binit ε counterterm hBi hε hZero hT hL hZ hε₁ hClear hSize hTerm r₀ r z₀ β
    hβ hN hrHalf hπ hTime hStages U μ Q U' μ' e hLen hReach hGap hTail hRare hr ht J y
  have hL₁ : 1 ≤ L := (le_max_left _ _).trans hL
  have hz₀ : 0 ≤ z₀ := by
    dsimp only [z₀,roughThreshold]
    have := Real.log_nonneg hL₁
    positivity
  have hβ₀ : 0 ≤ β := add_nonneg (div_nonneg hStr.le (Real.sqrt_nonneg _)) (by positivity)
  have hP := hMoment W q a ha hBi hε hZero hT hL₁ hz₀ hZ hStr hε₁ hClear hSize hTerm
    hrHalf hπ hTime hStages hLen hReach hGap hTail hRare y hp
  let X := physicalNormalizedMarkedPointState hm (mul_pos hu₀ hε) ht (physicalScreeningOnProduct m hm U q) r 0 y T
  have hEq : X = (fun ω => r^4*(physicalHeatSmoothedKernel ht (J ω) (0,y)).re) :=
    funext (physicalNormalizedMarkedPointState_eq_at_logRadius hm (mul_pos hu₀ hε) ht
      (physicalScreeningOnProduct m hm U q) r 0 y T)
  change eLpNorm (centeredKernelStatistic μ X) p μ ≤ _ at hP
  rw [← hEq]
  refine hP.trans (ENNReal.ofReal_le_ofReal ?_)
  have h := hM L ((le_max_right _ _).trans hL) hβ₀ hβ (le_refl z₀) hN
  exact (mul_le_mul_of_nonneg_left h hC).trans_eq (by ring)

end FixedMass
