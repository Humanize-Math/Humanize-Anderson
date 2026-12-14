import FixedMass.PhysicalGeometricTensorAtOne
import FixedMass.PhysicalRareWeightedUncenteredTail

/-! The nonlinear error of a geometric rare observation is a tail on
the full physical candidate product, at the retained terminal prefix. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

set_option maxHeartbeats 6200000 in
set_option maxRecDepth 3500 in
theorem exists_physicalGeometricRare_test_error
    {m δ α c A z₁ strength c₀ J Pcost H₀ B d a : ℝ} (hm : 0 < m) (hδ : 0 < δ)
    (hα : 0 < α) (hα' : 2*α < 1) (hc : 0 < c) (hA : 1 ≤ A) (hz₁ : 0 < z₁)
    (hstrength : 0 < strength) (hc₀ : 0 < c₀) (hJ : 0 < J) (hRate : Pcost < J)
    (hH₀ : 0 ≤ H₀) (hB : 16 ≤ B) (hd : 0 < d) {Btest : ℝ} (hBtest : 0 < Btest)
    (ha : 1 < a) (ha' : Real.log a ≤ Real.log (4/3)) {k₀ : ℕ} (hk₀ : 1 ≤ k₀)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ {I : Type} {l : Filter I} {S : I → ℕ} (Q : ∀ i, Fin (S i) → ScreeningRadius)
      (ell n : I → ℕ) (hN : ∀ i, ell i+n i ≤ S i)
      (L r₀ ε start stop T Bclamp C₀ : I → ℝ)
      (hr₀ : ∀ i, 0 < r₀ i) (hε : ∀ i, 0 < ε i) (hBclamp : ∀ i, 0 ≤ Bclamp i)
      (hL : Tendsto L l atTop),
      let t (j : ℕ) := (j:ℝ)*Real.log a
      let e (i : I) (j : ℕ) := if j=ell i+n i then stop i else t (j+1)
      let r (i : I) (v : ℝ) := r₀ i*Real.exp v
      let hr (i : I) (v : ℝ) := mul_pos (hr₀ i) (Real.exp_pos v)
      let R (i : I) := r i (T i)
      let U (i : I) := clampedScreeningInitial (hBclamp i) strength (ε i) (C₀ i)
        (φ.sample W (ε i)) (φ.measurable_sample W (ε i))
      let μ (i : I) := physicalScreeningProductLaw P (L i) (Q i)
      let q (i : I) := Q i ∘ Fin.castLE (hN i)
      let η (i : I) := r i (stop i)/R i
      let b (i : I) := r i (start i)/R i
      Tendsto b l (𝓝[>] (0:ℝ)) →
      (∀ᶠ i in l, 1+|Real.log (b i)| ≤ 20*(1+Real.log (L i))) →
      (∀ᶠ i in l, t (ell i) ≤ start i ∧ start i ≤ t (ell i+1) ∧ start i ≤ stop i ∧ stop i ≤ T i ∧
        t (ell i+n i) ≤ stop i ∧ stop i ≤ t (ell i+n i+1) ∧ R i ≤ 1/2 ∧
        2*Real.pi*R i ≤ 1 ∧ 4*(α*(R i)^2) ≤ 1 ∧ c₀*(L i)^(-(20:ℝ)) ≤ b i) →
      (∀ᶠ i in l, ∀ j, (Q i j).radius = screeningRadius (r₀ i) a (j.val+1)) →
      (∀ᶠ i in l, ∀ j : Fin (ell i+n i), (q i j).width = B*(q i j).radius ∧ (q i j).width ≤ 8 ∧
        0 < (q i j).delta) →
      (∀ᶠ i in l, ∀ (j : ℕ) (hj : j ≤ ell i+n i),
        screeningScheduleInputReach (q i ∘ Fin.castLE hj)+(ε i)*φ.radius ≤ H₀*r i (t j)) →
      (∀ᶠ i in l, ∀ (j : ℕ) (hj : j ≤ ell i+n i), ∀ v ∈ Icc (t j) (e i j), ∀ p,
        physicalScreeningGapAt m hm (hr i v) δ
          ((physicalScreeningValidOnProduct hm (U i) (q i ∘ Fin.castLE hj)).operator p)) →
      (∀ᶠ i in l, ∀ (j : ℕ) (hj : j ≤ ell i+n i) (v w : ℝ), v ∈ Icc (t j) (e i j) →
        w ∈ Icc (roughThreshold strength (L i) k₀) z₁ →
        physicalOrdinaryRoughTail P (L i) m hm (hr₀ i) hα (U i) (q i ∘ Fin.castLE hj) v w ≤
          A*Real.exp (-(c*(L i)*w^2))) →
      (∀ᶠ i in l, ∀ j : Fin (ell i+n i), let q₀ := q i ∘ Fin.castLE (Nat.le_of_lt j.isLt);
        physicalScreeningProductLaw P (L i) q₀ {p | screeningEnergy m hm (q i j)
          (physicalScreeningOnProduct m hm (U i) q₀) p 0 < 5*(q i j).delta} ≤
        ENNReal.ofReal (Real.exp (-(d*(L i))))) →
      ∀ {Jtest : Type} [Fintype Jtest] (w : Jtest → ℝ) (f k : I → Jtest → C(UnitTorus, ℝ))
        (s u : I → Jtest → ℝ) (hs : ∀ i j, α*cutoffTime (r₀ i) (stop i) ≤ s i j)
        (hu : ∀ i j, α*cutoffTime (r₀ i) (stop i) ≤ u i j)
        (Z : ∀ i, Ω × (Fin (S i) → UnitTorusCandidate) → ℝ),
      (∀ᶠ i in l, ∀ v ≤ stop i, ∀ x y, ‖physicalResidualTensorTest w (f i) (k i) (s i) (u i)
        (α*cutoffTime (r₀ i) v) (x,y)‖ ≤ (Btest/(R i)^2)*coarsePolynomialWeight (R i) x) →
      let G (i : I) := physicalMixedHeatTensorFunctional w (f i) (k i) (s i) (u i)
        (fun j ↦ (mul_pos hα (cutoffTime_pos (hr₀ i) _)).le.trans (hs i j))
        (fun j ↦ (mul_pos hα (cutoffTime_pos (hr₀ i) _)).le.trans (hu i j))
      let Y (i : I) p := G i (ordinaryEffectivePath hm (r₀ i)
        (physicalScreeningOnSchedulePrefix m hm (U i) (Q i) ((Nat.le_add_right (ell i) (n i)).trans (hN i))).operator (start i) p)
      let X (i : I) p := G i (ordinaryEffectivePath hm (r₀ i)
        (physicalScreeningOnSchedulePrefix m hm (U i) (Q i) (hN i)).operator (stop i) p)
      ∀ {Cstart Mstart : ℝ}, 0 ≤ Cstart → 0 ≤ Mstart →
      (∀ᶠ i in l, (μ i).real {p | Cstart*((1+|Real.log (b i)|)^4*(1/Real.sqrt (L i)+(b i)^2)+(b i)^3) <
        |centeredKernelStatistic (μ i) (Y i) p-Z i p|} ≤ Mstart*Real.exp (-(J*(L i)))) →
      Tendsto (fun i ↦ ∫ p,X i p ∂μ i) l (𝓝 0) →
      ∃ (E : I → ℝ) (J' : ℝ), Pcost < J' ∧ Tendsto E l (𝓝 0) ∧
        ∀ᶠ i in l, μ i {p | C*(η i)^2*(1+|Real.log (η i)|)^4+E i < ‖X i p-Z i p‖} ≤
          ENNReal.ofReal (Real.exp (-(J'*(L i)))) := by
  obtain ⟨C,D,hC,hD,hAtOne⟩ := eventually_physicalGeometricTensor_bounds_at_one hm hδ hα hα'
    hc hA hz₁ hstrength hc₀ hJ hH₀ hB hd hBtest ha ha' hk₀ φ W
  refine ⟨C,hC,?_⟩
  intro I l S Q ell n hN L r₀ ε start stop T Bclamp C₀ hr₀ hε hBclamp hL
    t e r hr R U μ q η b hb hLog hClock hRadius hStage hReach hGap hRough hRare
    Jtest _ w f k s u hs hu Z hTest G Y X Cstart Mstart hCstart hMstart hStart hMean
  letI (i : I) : IsProbabilityMeasure (μ i) := physicalScreeningProductLaw_isProbabilityMeasure P (L i) (Q i)
  let A₀ := 1+|Real.log c₀|+20+|Real.log strength|+1/2
  let M₀ := max 20 A₀
  have hM : 0 ≤ M₀ := (by norm_num : (0:ℝ) ≤ 20).trans (le_max_left _ _)
  have hBounds : ∀ᶠ i in l, ((n i:ℝ)+1) ≤ D*(1+Real.log (L i)) ∧
      (μ i).real {p | C*((n i:ℝ)+1)*(A₀*(1+Real.log (L i)))^4*(1/Real.sqrt (L i))*(1+Real.log (L i))^(2*k₀)+
        C*(η i)^2*(1+|Real.log (η i)|)^4 <
        |centeredKernelStatistic (μ i) (X i) p-centeredKernelStatistic (μ i) (Y i) p|} ≤
        ((n i:ℝ)+1)*(8*Real.exp (-(J*(L i)))) := by
    filter_upwards [hL.eventually hAtOne,hClock,hRadius,hStage,hReach,hGap,hRough,hRare,hTest] with
      i hA hTime hRadius hStage hReach hGap hRough hRare hTest
    letI : Fact (0 < (1:ℝ)/R i) := ⟨one_div_pos.mpr (hr i (T i))⟩
    exact hA (hN i) (Q i) (hr₀ i) (hε i) (hBclamp i) (C₀ i)
      hTime.1 hTime.2.1 hTime.2.2.1 hTime.2.2.2.1 hTime.2.2.2.2.1 hTime.2.2.2.2.2.1
      hTime.2.2.2.2.2.2.1 hTime.2.2.2.2.2.2.2.1 hTime.2.2.2.2.2.2.2.2.1 hTime.2.2.2.2.2.2.2.2.2
      hRadius hStage hReach hGap hRough hRare w (f i) (k i) (s i) (u i) (hs i) (hu i) hTest
  have hNotNeg : ∀ᶠ i in l, 0 ≤ 1+Real.log (L i) := (hL.eventually_ge_atTop (1:ℝ)).mono fun _ hi ↦
    add_nonneg zero_le_one (Real.log_nonneg hi)
  have hNewlog : ∀ᶠ i in l, 1+|Real.log (b i)| ≤ M₀*(1+Real.log (L i)) :=
    (hLog.and hNotNeg).mono fun i hi ↦ hi.1.trans (mul_le_mul_of_nonneg_right (le_max_left 20 A₀) hi.2)
  have hNewSuffix := ((hBounds.and hNotNeg).and (hL.eventually_ge_atTop (1:ℝ))).mono fun i hi ↦
    (measureReal_mono (fun p hp ↦
    (show C*((n i:ℝ)+1)*(A₀*(1+Real.log (L i)))^4*(1/Real.sqrt (L i))*(1+Real.log (L i))^(2*k₀)+
      C*(η i)^2*(1+|Real.log (η i)|)^4 ≤ C*((n i:ℝ)+1)*(M₀*(1+Real.log (L i)))^4*
        (1/Real.sqrt (L i))*(1+Real.log (L i))^(2*k₀)+C*(η i)^2*(1+|Real.log (η i)|)^4 from by
          have hA₀ : 0 ≤ A₀ := by dsimp only [A₀]; positivity
          have ha₀ := hi.1.2
          have hL₁ := zero_le_one.trans hi.2
          have hDiv : 0 ≤ 1/Real.sqrt (L i) := by positivity
          have hPow := pow_le_pow_left₀ (mul_nonneg hA₀ ha₀)
            (mul_le_mul_of_nonneg_right (le_max_right 20 A₀) ha₀) 4
          exact add_le_add_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hPow (mul_nonneg hC (by positivity))) hDiv) (pow_nonneg ha₀ _)) _).trans_lt hp)).trans hi.1.1.2
  obtain ⟨E,J',hJ',hE,hTail⟩ := exists_physicalNonlinearTensor_selectedEnvelope μ L η b n hL hb
    hD.le hC hCstart hM hMstart hRate k₀ (hBounds.mono fun _ h ↦ h.1)
    (fun i ↦ centeredKernelStatistic (μ i) (X i)) (fun i ↦ centeredKernelStatistic (μ i) (Y i)) Z
    hNewSuffix hStart hNewlog
  obtain ⟨E',hE',hTail'⟩ := eventually_measure_rareWeighted_uncentered_tail μ L η X Z E C J' 4 hE hMean hTail
  exact ⟨E',J',hJ',hE',hTail'⟩

end FixedMass
