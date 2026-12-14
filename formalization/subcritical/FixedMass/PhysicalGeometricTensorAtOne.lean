import FixedMass.PhysicalGeometricTensorBounds
import FixedMass.PhysicalSmallThresholdWeakCutoff

/-! The retained mixed tensor is used at observation threshold one. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass ENNReal Interval

noncomputable section
namespace FixedMass

set_option maxHeartbeats 6300000 in
set_option maxRecDepth 3000 in
theorem eventually_physicalGeometricTensor_bounds_at_one
    {m δ α c A z₁ strength c₀ J H₀ B d a : ℝ} (hm : 0 < m) (hδ : 0 < δ)
    (hα : 0 < α) (hα' : 2*α < 1) (hc : 0 < c) (hA : 1 ≤ A) (hz₁ : 0 < z₁)
    (hstrength : 0 < strength) (hc₀ : 0 < c₀) (hJ : 0 < J) (hH₀ : 0 ≤ H₀) (hB : 16 ≤ B) (hd : 0 < d) {Btest : ℝ} (hBtest : 0 < Btest)
    (ha : 1 < a) (ha' : Real.log a ≤ Real.log (4/3)) {k₀ : ℕ} (hk₀ : 1 ≤ k₀)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) :
    ∃ C' D' : ℝ, 0 ≤ C' ∧ 0 < D' ∧ ∀ᶠ L : ℝ in atTop,
      ∀ {N ℓ n : ℕ} (hN : ℓ+n ≤ N) (q : Fin N → ScreeningRadius)
      {r₀ ε start stop T Bclamp : ℝ} (hr₀ : 0 < r₀) (hε : 0 < ε) (hBclamp : 0 ≤ Bclamp)
      (counterterm : ℝ),
      let t (j : ℕ) := (j:ℝ)*Real.log a
      let e (j : ℕ) := if j=ℓ+n then stop else t (j+1)
      let r (v : ℝ) := r₀*Real.exp v
      let hr (v : ℝ) := mul_pos hr₀ (Real.exp_pos v)
      let R := r T
      ∀ [Fact (0 < (1:ℝ)/R)],
      let U := clampedScreeningInitial hBclamp strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let μ := physicalScreeningProductLaw P L q
      let q' := q ∘ Fin.castLE hN
      (t ℓ ≤ start) → (start ≤ t (ℓ+1)) → start ≤ stop → stop ≤ T →
      (t (ℓ+n) ≤ stop) → (stop ≤ t (ℓ+n+1)) → R ≤ 1/2 → 2*Real.pi*R ≤ 1 → 4*(α*R^2) ≤ 1 →
      c₀*L^(-(20:ℝ)) ≤ r start/R →
      (∀ j, (q j).radius = screeningRadius r₀ a (j.val+1)) →
      (∀ j : Fin (ℓ+n), (q' j).width = B*(q' j).radius ∧ (q' j).width ≤ 8 ∧ 0 < (q' j).delta) →
      (∀ (j : ℕ) (hj : j ≤ ℓ+n), screeningScheduleInputReach (q' ∘ Fin.castLE hj)+ε*φ.radius ≤ H₀*r (t j)) →
      (∀ (j : ℕ) (hj : j ≤ ℓ+n), ∀ v ∈ Icc (t j) (e j), ∀ p,
        physicalScreeningGapAt m hm (hr v) δ
          ((physicalScreeningValidOnProduct hm U (q' ∘ Fin.castLE hj)).operator p)) →
      (∀ (j : ℕ) (hj : j ≤ ℓ+n) (v w : ℝ), v ∈ Icc (t j) (e j) →
        w ∈ Icc (roughThreshold strength L k₀) z₁ →
        physicalOrdinaryRoughTail P L m hm hr₀ hα U (q' ∘ Fin.castLE hj) v w ≤ A*Real.exp (-(c*L*w^2))) →
      (∀ j : Fin (ℓ+n), let q₀ := q' ∘ Fin.castLE (Nat.le_of_lt j.isLt);
        physicalScreeningProductLaw P L q₀ {p | screeningEnergy m hm (q' j)
          (physicalScreeningOnProduct m hm U q₀) p 0 < 5*(q' j).delta} ≤
        ENNReal.ofReal (Real.exp (-(d*L)))) →
      ∀ {I : Type} [Fintype I] (δ₀ : I → ℝ) (f k : I → C(UnitTorus, ℝ)) (s u : I → ℝ)
        (hs : ∀ i, α*cutoffTime r₀ stop ≤ s i)
        (hu : ∀ i, α*cutoffTime r₀ stop ≤ u i),
      (∀ v ≤ stop, ∀ x y, ‖physicalResidualTensorTest δ₀ f k s u (α*cutoffTime r₀ v) (x,y)‖ ≤
        (Btest/R^2)*coarsePolynomialWeight R x) →
      let η := r stop/R
      let M := (1+|Real.log c₀|+20+|Real.log strength|+1/2)*(1+Real.log L)
      let G := physicalMixedHeatTensorFunctional δ₀ f k s u
        (fun i ↦ (mul_pos hα (cutoffTime_pos hr₀ _)).le.trans (hs i))
        (fun i ↦ (mul_pos hα (cutoffTime_pos hr₀ _)).le.trans (hu i))
      let X p := G (ordinaryEffectivePath hm r₀
        (physicalScreeningOnSchedulePrefix m hm U q ((Nat.le_add_right ℓ n).trans hN)).operator start p)
      let Y p := G (ordinaryEffectivePath hm r₀
        (physicalScreeningOnSchedulePrefix m hm U q hN).operator stop p)
      ((n:ℝ)+1) ≤ D'*(1+Real.log L) ∧
      μ.real {p | C'*((n:ℝ)+1)*M^4*(1/Real.sqrt L)*(1+Real.log L)^(2*k₀) +
        C'*η^2*(1+|Real.log η|)^4
        < |centeredKernelStatistic μ Y p-centeredKernelStatistic μ X p|} ≤
          ((n:ℝ)+1)*(8*Real.exp (-(J*L))) := by
  obtain ⟨C,hC,D,hD,hBounds⟩ := eventually_physicalGeometricTensor_bounds hm hδ hα hα' hc hA hz₁
    hstrength hc₀ hJ hH₀ hB hd hBtest ha ha' hk₀ φ W
  let C' := 2*C*max 1 (D+48*Real.exp 1)
  let D' := 2+(|Real.log c₀|+20)/Real.log a
  have hlogA := Real.log_pos ha
  have hC' : 0 ≤ C' := mul_nonneg (mul_nonneg (by norm_num) hC) (zero_le_one.trans (le_max_left _ _))
  have hD' : 0 < D' := by dsimp only [D']; positivity
  refine ⟨C',D',hC',hD',?_⟩
  have hζ := tendsto_roughThreshold_atTop_zero strength k₀
  filter_upwards [hBounds,hζ.eventually_le_const (show (0:ℝ) < 1 by norm_num),
    hζ.eventually_le_const hz₁,eventually_ge_atTop (1:ℝ)] with L hBounds hz₁' hz₀ hL
  intro N ℓ n hN q r₀ ε start stop T Bclamp hr₀ hε hBclamp counterterm
    t e r hr R _ U μ q' hStart₀ hStart₁ hOrder hStopT hStop₀ hStop₁ hRhalf hRπ hRtime hLower
    hQ hStageGeo hReach hGap hRough hRare I _ δ₀ f k s u hs hu hTest η M G X Y
  obtain ⟨hCount,hTail⟩ := hBounds hN q hr₀ hε hBclamp counterterm zero_lt_one le_rfl hz₁' hz₀
    hStart₀ hStart₁ hOrder hStopT hStop₀ hStop₁ hRhalf hRπ hRtime hLower hQ hStageGeo hReach hGap
    hRough hRare δ₀ f k s u hs hu hTest
  have hLog : 0 ≤ Real.log L := Real.log_nonneg hL
  have hM : 0 ≤ M := by
    dsimp only [M]
    exact mul_nonneg (by positivity) (add_nonneg zero_le_one hLog)
  have hCount' : (n:ℝ)+1 ≤ D'*(1+Real.log L) := by
    dsimp only [D']
    let x := Real.log L
    let b := |Real.log c₀|/Real.log a
    let d := 20/Real.log a
    have hb : 0 ≤ b := div_nonneg (abs_nonneg _) hlogA.le
    have hd : 0 ≤ d := div_nonneg (by norm_num) hlogA.le
    have hCnl : (n:ℝ) ≤ 1+b+d*x := by
      refine hCount.trans_eq ?_
      dsimp only [b,d,x]
      ring
    have hR : 0 ≤ (2+b)*x := mul_nonneg (by positivity) hLog
    have hRight : (2+(|Real.log c₀|+20)/Real.log a)*(1+Real.log L) = (2+b+d)*(1+x) := by
      dsimp only [b,d,x]
      ring
    rw [hRight]
    nlinarith only [hCnl,hd,hR]
  refine ⟨hCount',?_⟩
  have hC₁ : 2*C ≤ C' := le_mul_of_one_le_right (by positivity) (le_max_left _ _)
  have hC₂ : 2*C*(D+48*Real.exp 1) ≤ C' :=
    mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
  have hX : 0 ≤ ((n:ℝ)+1)*M^4*(1/Real.sqrt L)*(1+Real.log L)^(2*k₀) := by positivity
  have hY : 0 ≤ η^2*(1+|Real.log η|)^4 := by positivity
  have hMon : 2*C*(((n:ℝ)+1)*M^4*(1/Real.sqrt L)*(1+Real.log L)^(2*k₀)+
      (D+48*Real.exp 1)*η^2*(1+|Real.log η|)^4) ≤
      C'*((n:ℝ)+1)*M^4*(1/Real.sqrt L)*(1+Real.log L)^(2*k₀)+
        C'*η^2*(1+|Real.log η|)^4 := by
    calc
      _ = (2*C)*(((n:ℝ)+1)*M^4*(1/Real.sqrt L)*(1+Real.log L)^(2*k₀)) +
        (2*C*(D+48*Real.exp 1))*(η^2*(1+|Real.log η|)^4) := by ring
      _ ≤ C'*(((n:ℝ)+1)*M^4*(1/Real.sqrt L)*(1+Real.log L)^(2*k₀))+
        C'*(η^2*(1+|Real.log η|)^4) :=
        add_le_add (mul_le_mul_of_nonneg_right hC₁ hX) (mul_le_mul_of_nonneg_right hC₂ hY)
      _ = _ := by ring
  simp only [one_pow,Real.log_one,abs_zero,add_zero,mul_one,one_mul] at hTail
  exact (measureReal_mono (fun p hp ↦ hMon.trans_lt hp)).trans hTail

end FixedMass
