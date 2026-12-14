import FixedMass.PhysicalSmallThresholdStrict
import FixedMass.PhysicalCoarsePointPrefix

/-! The screened small-threshold continuation uses the true earlier
prefix point statistic and its physical covariance mass. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass ENNReal

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3000 in
theorem exists_eventually_physicalSmallThreshold_screened_strict_uniform_auxiliary_rate_with_margin
    {m δ α strength H C₀ b : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hstrength : 0 < strength)
    (hH : 0 ≤ H) (hC₀ : 0 ≤ C₀) (hb : 0 < b)
    {k₀ : ℕ} (hk₀ : 1 ≤ k₀) :
    ∃ B > 0, ∃ c₁ > 0, ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {I : Type*} {l : Filter I} (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      (L r ε B₀ C z : I → ℝ) (hL₀ : ∀ i, 0 < L i) (hL : Tendsto L l atTop)
      (hr : ∀ i, 0 < r i) (hB₀ : ∀ i, 0 ≤ B₀ i)
      (hScale : ∀ᶠ i in l, r i ≤ 1 ∧ 2*Real.pi*r i ≤ 1 ∧ 4*(α*(r i)^2) ≤ 1 ∧
        2*Real.sqrt (4*α) ≤ 1/r i ∧ 0 < ε i ∧ 0 < z i ∧ roughThreshold strength (L i) k₀ ≤ z i ∧ z i ≤ 1)
      (N ℓ : I → ℕ) (hℓ : ∀ i, ℓ i ≤ N i) (q : ∀ i, Fin (N i) → ScreeningRadius),
      ∀ {K : ℝ}, 0 ≤ K → ∀ p : ℕ, ∀ {c c₀ : ℝ}, 0 < c → c ≤ c₁ → 0 < c₀ →
      let ρ (i : I) := (L i)^(-20:ℝ)*r i
      let hρ (i : I) : 0 < ρ i := mul_pos (Real.rpow_pos_of_pos (hL₀ i) _) (hr i)
      let q' (i : I) := q i ∘ Fin.castLE (hℓ i)
      let ν (i : I) := physicalScreeningProductLaw P (L i) (q' i)
      let μ (i : I) := physicalScreeningProductLaw P (L i) (q i)
      let U₀ (i : I) := clampedScreeningInitial (hB₀ i) strength (ε i) (C i) (φ.sample W (ε i)) (φ.measurable_sample W (ε i))
      let U' (i : I) := physicalScreeningOnProduct m hm (U₀ i) (q' i)
      let U (i : I) := physicalScreeningOnProduct m hm (U₀ i) (q i)
      let V' (i : I) := fun p ↦ effectivePotential (cutoffGreen m ((ρ i)^2) hm (pow_pos (hρ i) 2)) ((U' i).operator p)
      let V (i : I) := fun p ↦ effectivePotential (cutoffGreen m ((r i)^2) hm (pow_pos (hr i) 2)) ((U i).operator p)
      let hρt (i : I) := mul_pos hα (sq_pos_of_pos (hρ i))
      let ht (i : I) := mul_pos hα (sq_pos_of_pos (hr i))
      let K₀ (i : I) (p : Ω × (Fin (ℓ i) → UnitTorusCandidate)) :=
        kernelPair (V' i p) (torusOperatorFourierBasis 1 0) (torusOperatorFourierBasis 1 0)
      let F (i : I) (x y : UnitTorus) (ω : Ω × (Fin (N i) → UnitTorusCandidate)) :=
        (r i)^6*(1+dist x y/r i)^16*(physicalHeatSmoothedKernel (ht i) (V i ω) (x,y)).re
      let G (i : I) (x y : UnitTorus) (ω : Ω × (Fin (N i) → UnitTorusCandidate)) :=
        (r i)^6*(1+dist x y/r i)^16*
          (physicalHeatSmoothedKernel (ht i) (V' i (screeningPrefixView (hℓ i) ω)) (x,y)).re
      (∀ᶠ i in l, screeningScheduleInputReach (q' i)+ε i*φ.radius ≤ H*ρ i) →
      (∀ᶠ i in l, ∀ᵐ ω ∂(ν i), physicalScreeningGapAt m hm (hρ i) δ ((U' i).operator ω)) →
      (∀ᶠ i in l, ∀ᵐ ω ∂(μ i), physicalScreeningGapAt m hm (hr i) δ ((U i).operator ω)) →
      (∀ᶠ i in l, ∀ x : UnitTorus,
        (ν i) (physicalRoughKernelGood (hρt i) (ρ i) (roughThreshold strength (L i) k₀) (V' i) x)ᶜ ≤
          ENNReal.ofReal (Real.exp (-(c₀*L i*(roughThreshold strength (L i) k₀)^2)))) →
      (∀ᶠ i in l, ‖(L i:ℂ)*physicalTestedCovariance (ν i) (K₀ i) (K₀ i)‖ ≤ C₀) →
      (∀ᶠ i in l, ∀ x y, dist x y/r i ≤ (B+2)*(1+|Real.log (z i)|) →
        |∫ ω, F i x y ω ∂(μ i)| ≤ z i/4) →
      (∀ᶠ i in l, ∀ x y, dist x y/r i ≤ (B+2)*(1+|Real.log (z i)|) →
        (μ i).real {ω | z i/4 < |centeredKernelStatistic (μ i) (F i x y) ω-
          centeredKernelStatistic (μ i) (G i x y) ω|} ≤ K*(L i)^p*Real.exp (-(b*L i*(z i)^2))) →
      ∀ᶠ i in l, ∀ o : UnitTorus,
        (μ i).real (physicalRoughKernelGood (ht i) (r i) (7*z i/8) (V i) o)ᶜ <
          Real.exp (-(c*L i*(z i)^2)) := by
  obtain ⟨B,hB,hStrict⟩ := exists_eventually_physicalSmallThreshold_strict_of_point_bounds_with_margin hm hδ hα hstrength
  let B' := B+2
  obtain ⟨a,ha,hLinUniform⟩ := exists_eventually_measure_physicalWeightedScreenedLinearPoint_tail_uniform
    (D := B') hm hδ hα hstrength hH hC₀ (by dsimp only [B']; positivity) hk₀
  let c₁ := min a b/2
  have hc₁ : 0 < c₁ := half_pos (lt_min ha hb)
  refine ⟨B,hB,c₁,hc₁,?_⟩
  intro Ω _ P _ I l φ W L r ε B₀ C z hL₀ hL hr hB₀ hScale N ℓ hℓ q
  have hSc : ∀ᶠ i in l, r i ≤ 1 ∧ 0 < ε i ∧ 0 < z i ∧ z i ≤ 1 :=
    hScale.mono fun _ h ↦ ⟨h.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2.2⟩
  have hPer := hScale.mono fun _ h ↦ h.2.2.2.1
  have hCut := hScale.mono fun _ h ↦ h.2.2.2.2.2.2.1
  let q' (i : I) := q i ∘ Fin.castLE (hℓ i)
  intro K hK p c c₀ hc hcc hc₀ ρ hρ q'' ν μ U₀ U' U V' V hρt ht K₀ F G hReach hGap' hGap hRough hCov hMean hRem
  have hca : c < a := hcc.trans_lt ((half_lt_self (lt_min ha hb)).trans_le (min_le_left _ _))
  have hcb : c < b := hcc.trans_lt ((half_lt_self (lt_min ha hb)).trans_le (min_le_right _ _))
  have hSc' : ∀ᶠ i in l, r i ≤ 1 ∧ 2*Real.pi*r i ≤ 1 ∧ 4*(α*(r i)^2) ≤ 1 ∧
      2*Real.sqrt (2*α) ≤ 1/r i ∧ 0 < z i ∧ roughThreshold strength (L i) k₀ ≤ z i ∧ z i ≤ 1 := by
    filter_upwards [hScale] with i hi
    have h := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (show 2*α ≤ 4*α by linarith only [hα])) (by norm_num : (0:ℝ) ≤ 2)
    exact ⟨hi.1,hi.2.1,hi.2.2.1,h.trans hi.2.2.2.1,hi.2.2.2.2.2⟩
  letI (i : I) : IsProbabilityMeasure (μ i) := physicalScreeningProductLaw_isProbabilityMeasure P (L i) (q i)
  have hLin' : ∀ᶠ i in l, ∀ x y, dist x y/r i ≤ B'*(1+|Real.log (z i)|) →
      (μ i).real {ω | z i/4 < |centeredKernelStatistic (μ i) (G i x y) ω|} ≤
        2*Real.exp (-(a*L i*(z i)^2)) := by
    filter_upwards [hLinUniform φ W L r ε B₀ C z hL₀ hL hr hB₀ hSc hPer hCut ℓ q'
      hc₀ hReach hGap' hRough hCov] with i hi
    intro x y hSep
    have hEq := measureReal_centered_physicalWeightedPoint_eq_prefix (P := P) (r := r i)
      (hℓ i) hm (hρ i) (ht i) (U₀ i) (q i) (L i) x y (z i/4)
    exact hEq.trans_le (hi x y hSep)
  exact hStrict μ U L r z hL hr hk₀ hSc' hGap
    (fun i x y ↦ centeredKernelStatistic (μ i) (G i x y)) hc hca hcb hK p hMean hLin' hRem

set_option maxHeartbeats 2100000 in
theorem exists_eventually_physicalSmallThreshold_screened_strict_uniform_auxiliary_rate
    {m δ α strength H C₀ b : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hstrength : 0 < strength)
    (hH : 0 ≤ H) (hC₀ : 0 ≤ C₀) (hb : 0 < b)
    {k₀ : ℕ} (hk₀ : 1 ≤ k₀) :
    ∃ B > 0, ∃ c₁ > 0, ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {I : Type*} {l : Filter I} (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      (L r ε B₀ C z : I → ℝ) (hL₀ : ∀ i, 0 < L i) (hL : Tendsto L l atTop)
      (hr : ∀ i, 0 < r i) (hB₀ : ∀ i, 0 ≤ B₀ i)
      (hScale : ∀ᶠ i in l, r i ≤ 1 ∧ 2*Real.pi*r i ≤ 1 ∧ 4*(α*(r i)^2) ≤ 1 ∧
        2*Real.sqrt (4*α) ≤ 1/r i ∧ 0 < ε i ∧ 0 < z i ∧ roughThreshold strength (L i) k₀ ≤ z i ∧ z i ≤ 1)
      (N ℓ : I → ℕ) (hℓ : ∀ i, ℓ i ≤ N i) (q : ∀ i, Fin (N i) → ScreeningRadius),
      ∀ {K : ℝ}, 0 ≤ K → ∀ p : ℕ, ∀ {c c₀ : ℝ}, 0 < c → c ≤ c₁ → 0 < c₀ →
      let ρ (i : I) := (L i)^(-20:ℝ)*r i
      let hρ (i : I) : 0 < ρ i := mul_pos (Real.rpow_pos_of_pos (hL₀ i) _) (hr i)
      let q' (i : I) := q i ∘ Fin.castLE (hℓ i)
      let ν (i : I) := physicalScreeningProductLaw P (L i) (q' i)
      let μ (i : I) := physicalScreeningProductLaw P (L i) (q i)
      let U₀ (i : I) := clampedScreeningInitial (hB₀ i) strength (ε i) (C i) (φ.sample W (ε i)) (φ.measurable_sample W (ε i))
      let U' (i : I) := physicalScreeningOnProduct m hm (U₀ i) (q' i)
      let U (i : I) := physicalScreeningOnProduct m hm (U₀ i) (q i)
      let V' (i : I) := fun p ↦ effectivePotential (cutoffGreen m ((ρ i)^2) hm (pow_pos (hρ i) 2)) ((U' i).operator p)
      let V (i : I) := fun p ↦ effectivePotential (cutoffGreen m ((r i)^2) hm (pow_pos (hr i) 2)) ((U i).operator p)
      let hρt (i : I) := mul_pos hα (sq_pos_of_pos (hρ i))
      let ht (i : I) := mul_pos hα (sq_pos_of_pos (hr i))
      let K₀ (i : I) (p : Ω × (Fin (ℓ i) → UnitTorusCandidate)) :=
        kernelPair (V' i p) (torusOperatorFourierBasis 1 0) (torusOperatorFourierBasis 1 0)
      let F (i : I) (x y : UnitTorus) (ω : Ω × (Fin (N i) → UnitTorusCandidate)) :=
        (r i)^6*(1+dist x y/r i)^16*(physicalHeatSmoothedKernel (ht i) (V i ω) (x,y)).re
      let G (i : I) (x y : UnitTorus) (ω : Ω × (Fin (N i) → UnitTorusCandidate)) :=
        (r i)^6*(1+dist x y/r i)^16*
          (physicalHeatSmoothedKernel (ht i) (V' i (screeningPrefixView (hℓ i) ω)) (x,y)).re
      (∀ᶠ i in l, screeningScheduleInputReach (q' i)+ε i*φ.radius ≤ H*ρ i) →
      (∀ᶠ i in l, ∀ᵐ ω ∂(ν i), physicalScreeningGapAt m hm (hρ i) δ ((U' i).operator ω)) →
      (∀ᶠ i in l, ∀ᵐ ω ∂(μ i), physicalScreeningGapAt m hm (hr i) δ ((U i).operator ω)) →
      (∀ᶠ i in l, ∀ x : UnitTorus,
        (ν i) (physicalRoughKernelGood (hρt i) (ρ i) (roughThreshold strength (L i) k₀) (V' i) x)ᶜ ≤
          ENNReal.ofReal (Real.exp (-(c₀*L i*(roughThreshold strength (L i) k₀)^2)))) →
      (∀ᶠ i in l, ‖(L i:ℂ)*physicalTestedCovariance (ν i) (K₀ i) (K₀ i)‖ ≤ C₀) →
      (∀ᶠ i in l, ∀ x y, dist x y/r i ≤ (B+2)*(1+|Real.log (z i)|) →
        |∫ ω, F i x y ω ∂(μ i)| ≤ z i/4) →
      (∀ᶠ i in l, ∀ x y, dist x y/r i ≤ (B+2)*(1+|Real.log (z i)|) →
        (μ i).real {ω | z i/4 < |centeredKernelStatistic (μ i) (F i x y) ω-
          centeredKernelStatistic (μ i) (G i x y) ω|} ≤ K*(L i)^p*Real.exp (-(b*L i*(z i)^2))) →
      ∀ᶠ i in l, ∀ o : UnitTorus,
        (μ i).real (physicalRoughKernelGood (ht i) (r i) (z i) (V i) o)ᶜ <
          Real.exp (-(c*L i*(z i)^2)) := by
  obtain ⟨B,hB,c₁,hc₁,hMain⟩ := exists_eventually_physicalSmallThreshold_screened_strict_uniform_auxiliary_rate_with_margin hm hδ hα hstrength hH hC₀ hb hk₀
  refine ⟨B,hB,c₁,hc₁,?_⟩
  intro Ω _ P _ I l φ W L r ε B₀ C z hL₀ hL hr hB₀ hScale N ℓ hℓ q
    K hK p c c₀ hc hcc hc₀ ρ hρ q' ν μ U₀ U' U V' V hρt ht K₀ F G hReach hGap' hGap hRough hCov hMean hRem
  have hMargin := hMain φ W L r ε B₀ C z hL₀ hL hr hB₀ hScale N ℓ hℓ q hK p hc hcc hc₀
    hReach hGap' hGap hRough hCov hMean hRem
  filter_upwards [hMargin,hScale] with i hi hSc
  intro o
  have hz : 0 < z i := hSc.2.2.2.2.2.1
  exact (measureReal_physicalRoughKernelBad_antitone (μ i) (ht i) (V i) o
    (show 7*z i/8 ≤ z i by linarith only [hz])).trans_lt (hi o)

end FixedMass
