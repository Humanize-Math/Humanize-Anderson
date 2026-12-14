import FixedMass.PhysicalRareReachedTensorTail
import FixedMass.PhysicalRareChronologicalProbeBudget
import FixedMass.PhysicalRareProbeMean
import FixedMass.PhysicalRareTestTimes

/-! The selected geometric error for one compact weighted probe. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

set_option maxHeartbeats 6100000 in
set_option maxRecDepth 3500 in
theorem exists_physicalRareReachedProbe_error
    {m δ α rate A z₁ strength J Pcost H B d a : ℝ} (hm : 0 < m) (hδ : 0 < δ)
    (hα : 0 < α) (hα' : 2*α < 1) (hRate : 0 < rate) (hA : 1 ≤ A) (hz₁ : 0 < z₁)
    (hstrength : 0 < strength) (hJ : 0 < J) (hCost : Pcost < J)
    (hH : 0 ≤ H) (hB : 16 ≤ B) (hd : 0 < d)
    (ha : 1 < a) (ha' : Real.log a ≤ Real.log (4/3)) {k₀ : ℕ} (hk₀ : 1 ≤ k₀)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ {N : ℕ → ℕ} (q : ∀ n, Fin (N n) → ScreeningRadius)
      (head cut : ℕ → ℕ) (hHead : ∀ n, head n ≤ N n) (hCut : ∀ n, cut n ≤ N n)
      (L r₀ ε stop T clamp C₀ floor : ℕ → ℝ)
      (hL₀ : ∀ n, 0 < L n) (hL : Tendsto L atTop atTop)
      (hr₀ : ∀ n, 0 < r₀ n) (hε : ∀ n, 0 < ε n) (hClamp : ∀ n, 0 ≤ clamp n),
      let t (j : ℕ) := (j:ℝ)*Real.log a
      let start (n : ℕ) := max 0 (T n-20*Real.log (L n))
      let r (n : ℕ) (v : ℝ) := r₀ n*Real.exp v
      let R (n : ℕ) := r n (T n)
      let η (n : ℕ) := r n (stop n)/R n
      let b (n : ℕ) := r n (start n)/R n
      let U (n : ℕ) := clampedScreeningInitial (hClamp n) strength (ε n) (C₀ n)
        (φ.sample W (ε n)) (φ.measurable_sample W (ε n))
      let μ (n : ℕ) := physicalScreeningProductLaw P (L n) (q n)
      (∀ n, PhysicalOrdinaryReachedWindow P hm (hr₀ n) hα (L n) δ a B H (ε n*φ.radius)
        rate d A (floor n) z₁ (T n) (U n) (q n)) →
      (∀ᶠ n in atTop, ∀ w ∈ Icc (roughThreshold strength (L n) k₀) z₁, floor n ≤ w) →
      (∀ᶠ n in atTop, cut n < N n ∧ t (cut n) ≤ stop n ∧ stop n ≤ t (cut n+1) ∧ stop n ≤ T n) →
      (∀ᶠ n in atTop, t (head n) ≤ start n ∧ start n < t (head n+1)) →
      Tendsto (fun n ↦ r₀ n/R n) atTop (𝓝 0) →
      Tendsto (fun n ↦ 1/R n) atTop atTop →
      ∀ {η₀ : ℝ}, 0 < η₀ → Tendsto η atTop (𝓝 η₀) →
      ∀ {f k : C(Coordinates 4, ℝ)}
        (hfc : HasCompactSupport (f : Coordinates 4 → ℝ)) (hkc : HasCompactSupport (k : Coordinates 4 → ℝ))
        (Z : ∀ n, Ω × (Fin (N n) → UnitTorusCandidate) → ℝ),
      let a := rareWeightedProbeNorm f*rareWeightedProbeNorm k
      let F (n : ℕ) (_ : Unit) := letI : Fact (0 < 1/R n) := ⟨one_div_pos.mpr (mul_pos (hr₀ n) (Real.exp_pos _))⟩
        rarePhysicalOuterTestDefault (1/R n) f hfc
      let K (n : ℕ) (_ : Unit) := letI : Fact (0 < 1/R n) := ⟨one_div_pos.mpr (mul_pos (hr₀ n) (Real.exp_pos _))⟩
        rarePhysicalOuterTestDefault (1/R n) k hkc
      let s (n : ℕ) (_ : Unit) := α*cutoffTime (r₀ n) (stop n)
      let hTime (n : ℕ) := (mul_pos hα (cutoffTime_pos (hr₀ n) (stop n))).le
      let G (n : ℕ) := physicalMixedHeatTensorFunctional (fun _ : Unit ↦ a⁻¹) (F n) (K n) (s n) (s n)
        (fun _ ↦ hTime n) (fun _ ↦ hTime n)
      let G₀ (n : ℕ) := physicalMixedHeatTensorFunctional (fun _ : Unit ↦ 1) (F n) (K n) (s n) (s n)
        (fun _ ↦ hTime n) (fun _ ↦ hTime n)
      let Y (n : ℕ) p := G n (ordinaryEffectivePath hm (r₀ n)
        (physicalScreeningOnSchedulePrefix m hm (U n) (q n) (hHead n)).operator (start n) p)
      let X₀ (n : ℕ) p := G₀ n (ordinaryEffectivePath hm (r₀ n)
        (physicalScreeningOnSchedulePrefix m hm (U n) (q n) (hCut n)).operator (stop n) p)
      let ν (n : ℕ) := physicalScreeningProductLaw P (L n) (q n ∘ Fin.castLE (hCut n))
      let b₀ (n : ℕ) := Real.exp (stop n)*r₀ n
      let hb₀ (n : ℕ) := mul_pos (Real.exp_pos (stop n)) (hr₀ n)
      let V (n : ℕ) := effectivePotential (cutoffGreen m ((b₀ n)^2) hm (pow_pos (hb₀ n) 2)) ∘
        (physicalScreeningValidOnProduct hm (U n) (q n ∘ Fin.castLE (hCut n))).operator
      let F₁ (n : ℕ) := physicalRelativeCumulant (ν n) (mul_pos hα (sq_pos_of_pos (hb₀ n)))
        (fun _ : Fin 1 ↦ V n) physicalMeanEndpointOrder
      0 < a →
      ∀ (A₀ D : ℕ → ℝ), Tendsto A₀ atTop (𝓝 0) → Tendsto D atTop (𝓝 0) →
      (∀ᶠ n in atTop, |physicalNormalizedMean P (L n) m hm (r₀ n) (hClamp n) strength (ε n)
        (φ.sample W (ε n)) (φ.measurable_sample W (ε n)) (q n ∘ Fin.castLE (hCut n))
        (unitTorusConstantDomain : UnitTorusL2) (C₀ n,stop n)| ≤ A₀ n ∧
        ordinaryCumulantNorm 1 (b₀ n) (removeCumulantDiagonal (α*(b₀ n)^2) (F₁ n)) ≤ D n) →
      ∀ {Cstart Mstart : ℝ}, 0 ≤ Cstart → 0 ≤ Mstart →
      (∀ᶠ n in atTop, (μ n).real {p | Cstart*((1+|Real.log (b n)|)^4*(1/Real.sqrt (L n)+(b n)^2)+(b n)^3) <
        |centeredKernelStatistic (μ n) (Y n) p-a⁻¹*Z n p|} ≤ Mstart*Real.exp (-(J*(L n)))) →
      ∃ (E : ℕ → ℝ) (J' : ℝ), Pcost < J' ∧ Tendsto E atTop (𝓝 0) ∧
        ∀ᶠ n in atTop, μ n {p | C*(η n)^2*(1+|Real.log (η n)|)^4*a+E n < ‖X₀ n p-Z n p‖} ≤
          ENNReal.ofReal (Real.exp (-(J'*(L n)))) := by
  obtain ⟨Btest,hBtest,hBudget⟩ := exists_physicalRare_normalized_probe_budget hα
  obtain ⟨C,hC,hTest⟩ := exists_physicalRareReachedTensor_test_error hm hδ hα hα' hRate hA hz₁
    hstrength hJ hCost hH hB hd (zero_lt_one.trans_le hBtest) ha ha' hk₀ φ W
  obtain ⟨Dmean,Kmean,hDmean,hKmean,hMean⟩ := exists_abs_physicalRareProbeMean_of_true_prefix_bands hm hδ hα
  refine ⟨C,hC,?_⟩
  intro N q head cut hHead hCut L r₀ ε stop T clamp C₀ floor hL₀ hL hr₀ hε hClamp
    t start r R η b U μ hWin hFloor hStop hStart hMicro hPeriod η₀ hη₀ hη f k hfc hkc Z
    a F K s hTime G G₀ Y X₀ ν b₀ hb₀ V F₁ ha' A₀ D hA₀ hD hBands Cstart Mstart hCstart hMstart hStartRate
  let X (n : ℕ) p := G n (ordinaryEffectivePath hm (r₀ n)
    (physicalScreeningOnSchedulePrefix m hm (U n) (q n) (hCut n)).operator (stop n) p)
  have hMeanTimes : Tendsto (fun n ↦ b₀ n/R n) atTop (𝓝 η₀) := by
    refine hη.congr fun n ↦ ?_
    dsimp only [η,b₀,r]
    rw [mul_comm (r₀ n)]
  have hChart : Tendsto (fun n ↦ 1/R n) atTop atTop := hPeriod
  have hCharts := (eventually_compactSupport_subset_rareCenteredOpenCell hChart hfc).and
    (eventually_compactSupport_subset_rareCenteredOpenCell hChart hkc)
  have hGap (n : ℕ) (hn : cut n<N n) (hlo : t (cut n) ≤ stop n) (hhi : stop n ≤ t (cut n+1)) :
      ∀ p, physicalScreeningGapAt m hm (hb₀ n) δ
        ((physicalScreeningValidOnProduct hm (U n) (q n ∘ Fin.castLE (hCut n))).operator p) := by
    intro p
    have hh := (hWin n).gap (cut n) (hCut n) (stop n)
      ⟨hlo,hhi.trans_eq (if_neg hn.ne).symm⟩ p
    exact (physicalScreeningGapAt_congr_radius hm (mul_comm (r₀ n) (Real.exp (stop n))) _).1 hh
  have hResid : ∀ᶠ n in atTop, ∀ v ≤ stop n, ∀ x y, ‖physicalResidualTensorTest (fun _ : Unit ↦ a⁻¹)
        (F n) (K n) (s n) (s n) (α*cutoffTime (r₀ n) v) (x,y)‖ ≤ (Btest/(R n)^2)*coarsePolynomialWeight (R n) x := by
    filter_upwards [hCharts,hStop] with n hn ht
    let hR := mul_pos (hr₀ n) (Real.exp_pos (T n))
    letI : Fact (0 < 1/R n) := ⟨one_div_pos.mpr hR⟩
    have hTime₀ : cutoffTime (r₀ n) (stop n) ≤ (R n)^2 := by
      rw [cutoffTime_eq_logRadius_sq]
      exact pow_le_pow_left₀ (mul_nonneg (hr₀ n).le (Real.exp_nonneg _))
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht.2.2.2) (hr₀ n).le) 2
    have h := (hBudget hR (hr₀ n) hTime₀ hfc hkc hn.1 hn.2 ha').1
    simpa only [F,K,s,rarePhysicalOuterTestDefault_eq _ _ hn.1,rarePhysicalOuterTestDefault_eq _ _ hn.2] using h
  have hMeanBound : ∀ᶠ n in atTop, |∫ p,X n p ∂μ n| ≤ Dmean*(R n/b₀ n)^2*(Kmean*A₀ n+D n) := by
    filter_upwards [hBands,hCharts,hStop] with n hBnd hChart ht
    let hR := mul_pos (hr₀ n) (Real.exp_pos (T n))
    letI : Fact (0 < 1/R n) := ⟨one_div_pos.mpr hR⟩
    have h := hMean φ W (hr₀ n) (hε n) (hClamp n) hR strength (C₀ n) (L n) (stop n)
      (hCut n) (q n) hfc hkc hChart.1 hChart.2 ha'
      (hGap n ht.1 ht.2.1 ht.2.2.1) hBnd.1 hBnd.2
    simpa only [X,G,F,K,s,rarePhysicalOuterTestDefault_eq _ _ hChart.1,rarePhysicalOuterTestDefault_eq _ _ hChart.2]
      using h
  have hA₁ : Tendsto (fun n ↦ Kmean*A₀ n+D n) atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero] using (hA₀.const_mul Kmean).add hD
  have hMeanZero := tendsto_physicalRareTensor_mean_zero_of_band R b₀ (fun n ↦ ∫ p,X n p ∂μ n)
    hη₀ hDmean hMeanTimes (fun n ↦ Kmean*A₀ n+D n) hA₁ hMeanBound
  obtain ⟨E,J',hJ',hE,hTail⟩ := hTest q head cut hHead hCut L r₀ ε stop T clamp C₀ floor
    hL₀ hL hr₀ hε hClamp hWin hFloor hStop hStart hMicro hη₀ hη (fun _ : Unit ↦ a⁻¹)
    F K (fun n p ↦ a⁻¹*Z n p) hResid hCstart hMstart hStartRate hMeanZero
  have hX (n : ℕ) (p : Ω × (Fin (N n) → UnitTorusCandidate)) : X n p = a⁻¹*X₀ n p :=
    physicalMixedHeatTensorFunctional_single_smul a⁻¹ (hTime n) (hTime n) (F n ()) (K n ()) _
  have hTail' : ∀ᶠ n in atTop, μ n {p | C*(η n)^2*(1+|Real.log (η n)|)^4+E n <
      ‖a⁻¹*X₀ n p-a⁻¹*Z n p‖} ≤ ENNReal.ofReal (Real.exp (-(J'*(L n)))) :=
    hTail.mono fun n hn ↦ by
      change μ n {p | C*(η n)^2*(1+|Real.log (η n)|)^4+E n < ‖X n p-a⁻¹*Z n p‖} ≤ _ at hn
      simpa only [hX] using hn
  obtain ⟨E',hE',hTail'⟩ := exists_rareWeighted_unnormalized_error_tail μ L η X₀ Z ha' 4 E hE hTail'
  exact ⟨E',J',hJ',hE',hTail'⟩

end FixedMass
