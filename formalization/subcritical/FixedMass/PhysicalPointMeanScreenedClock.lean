import FixedMass.PhysicalPointMeanOrdinaryBand
import FixedMass.PhysicalPointMeanClockBudget
import FixedMass.PhysicalNonlinearPrefix

/-! The mean at a smaller true prefix and the late point differences
give the mean bound for the full marked sample in the small-threshold
argument. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass Topology InnerProductSpace

noncomputable section
namespace FixedMass

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3000 in
theorem eventually_physicalScreenedPointMean_of_ordinary_band
    {I : Type*} {l : Filter I} {Ω : I → Type} [∀ i, MeasurableSpace (Ω i)]
    (P : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (P i)]
    (φ : UnitTorusMollifier) (W : ∀ i, WhiteNoiseLaw (volume : Measure UnitTorus) (P i))
    {m δ α a Bclamp strength A D C N F : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (ha : 1 < a)
    (hBc : 0 ≤ Bclamp) (hstrength : 0 < strength) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hC : 0 ≤ C) (hN : 0 ≤ N) (hF : 0 ≤ F) {k₀ j : ℕ} (hk₀ : 1 ≤ k₀)
    (ε z r₀ v u Cterm : I → ℝ) (hε : ∀ i, 0 < ε i) (hr₀ : ∀ i, 0 < r₀ i)
    (hL : Tendsto (fun i ↦ logCutoff (ε i)) l atTop) (hz : Tendsto z l (𝓝[>] (0:ℝ)))
    (n p : I → ℕ) (hp : ∀ i, p i ≤ n i) (q : ∀ i, Fin (n i) → ScreeningRadius) :
    let L (i : I) := logCutoff (ε i)
    let b (i : I) := Real.exp (v i)*r₀ i
    let hb (i : I) : 0 < b i := mul_pos (Real.exp_pos (v i)) (hr₀ i)
    let R (i : I) := Real.exp (u i)*r₀ i
    let hR (i : I) : 0 < R i := mul_pos (Real.exp_pos (u i)) (hr₀ i)
    let θ (i : I) := α*(R i)^2
    let hθ (i : I) : 0 < θ i := mul_pos hα (sq_pos_of_pos (hR i))
    let q₀ (i : I) := q i ∘ Fin.castLE (hp i)
    let μ (i : I) := physicalScreeningProductLaw (P i) (L i) (q i)
    let μ₀ (i : I) := physicalScreeningProductLaw (P i) (L i) (q₀ i)
    let U (i : I) := clampedScreeningInitial hBc strength (ε i) (Cterm i)
      (φ.sample (W i) (ε i)) (φ.measurable_sample (W i) (ε i))
    let U₀ (i : I) := physicalScreeningValidOnProduct hm (U i) (q₀ i)
    let X (i : I) := ordinaryEffectivePath hm (r₀ i) (U₀ i).operator (v i)
    let Y (i : I) := ordinaryEffectivePath hm (r₀ i)
      (physicalScreeningOnSchedulePrefix m hm (U i) (q i) (hp i)).operator (v i)
    let Z (i : I) := ordinaryEffectivePath hm (r₀ i) (physicalScreeningOnProduct m hm (U i) (q i)).operator (u i)
    let M (K : ∀ i, Ω i × (Fin (n i) → UnitTorusCandidate) → UnitTorusOperator) (i : I) (x y : UnitTorus) :=
      ∫ ω, (R i)^6*(physicalHeatSmoothedKernel (hθ i) (K i ω) (x,y)).re ∂(μ i)
    (∀ᶠ i in l, roughThreshold strength (L i) k₀ ≤ z i ∧ R i = a*b i ∧
      b i ≤ 1 ∧ 2*Real.pi*(b i) ≤ 1 ∧ 4*(α*(b i)^2) ≤ 1 ∧ 2*Real.sqrt (2*α) ≤ 1/R i) →
    (∀ᶠ i in l, ∀ ω, physicalScreeningGapAt m hm (hb i) δ ((U₀ i).operator ω)) →
    (∀ᶠ i in l, |physicalNormalizedMean (P i) (L i) m hm (r₀ i) hBc strength (ε i)
      (φ.sample (W i) (ε i)) (φ.measurable_sample (W i) (ε i)) (q₀ i)
      (unitTorusConstantDomain : UnitTorusL2) (Cterm i,v i)| ≤ A*(coupling strength (ε i))^2) →
    (∀ᶠ i in l, ordinaryCumulantNorm 1 (b i) (removeCumulantDiagonal (α*cutoffTime (r₀ i) (v i))
      (physicalRelativeCumulant (μ₀ i) (mul_pos hα (cutoffTime_pos (hr₀ i) (v i))) (fun _ : Fin 1 ↦ X i)
        physicalMeanEndpointOrder)) ≤ D*(1+Real.log (L i))^j*(coupling strength (ε i))^2) →
    (∀ᶠ i in l, ∀ x y, |M Z i x y-M Y i x y| ≤ N*C*((roughThreshold strength (L i) k₀)^2+(L i)⁻¹)) →
    ∀ᶠ i in l, ∀ x y, dist x y/R i ≤ F*(1+|Real.log (z i)|) →
      |∫ ω, (R i)^6*(1+dist x y/R i)^16*(physicalHeatSmoothedKernel (hθ i) (Z i ω) (x,y)).re ∂(μ i)| ≤ z i/4 := by
  intro L b hb R hR θ hθ q₀ μ μ₀ U U₀ X Y Z M hScale hGap hMean hProj hLate
  obtain ⟨B,γ,K,hB,hγ,hK,hEarly⟩ := exists_physicalEarlyPointMean_of_ordinary_band hm hδ hα ha
  let g (i : I) := coupling strength (ε i)
  let a₀ (i : I) := A*(g i)^2
  let d₀ (i : I) := D*(1+Real.log (L i))^j*(g i)^2
  let profile (i : I) := K*a₀ i+d₀ i
  have hC₀ : 0 ≤ (K*A+D)*strength^2 := by positivity
  have hProfile : ∀ᶠ i in l, 0 ≤ profile i ∧ profile i ≤ (K*A+D)*strength^2*(1+Real.log (L i))^j/(L i) := by
    filter_upwards [hL.eventually_ge_atTop (1:ℝ)] with i hiL
    have hlog := Real.log_nonneg hiL
    have hPow₁ : 1 ≤ (1+Real.log (L i))^j := one_le_pow₀ (le_add_of_nonneg_right hlog)
    have hg : (g i)^2 = strength^2/(L i) := by
      change (strength/Real.sqrt (L i))^2 = _
      rw [div_pow,Real.sq_sqrt (zero_le_one.trans hiL)]
    refine ⟨by dsimp only [profile,a₀,d₀]; positivity,?_⟩
    have h := le_mul_of_one_le_right (show 0 ≤ K*A*(g i)^2 by positivity) hPow₁
    change K*(A*(g i)^2)+D*(1+Real.log (L i))^j*(g i)^2 ≤ _
    refine (add_le_add_right ((mul_assoc K A _).symm.le.trans h) _).trans_eq ?_
    rw [hg]
    generalize (1+Real.log (L i))^j = P
    ring
  have hPoint : ∀ᶠ i in l, ∀ x y, let H := (2/γ)*Real.log (L i);
      (1+dist x y/R i)^16*|M Y i x y| ≤ B*((1+H)^8*profile i+Real.exp (-(γ/2)*H)) := by
    filter_upwards [hScale,hGap,hMean,hProj,hL.eventually_ge_atTop (1:ℝ)] with i hiS hiG hiM hiP hiL
    intro x y H
    letI : Fact (0 < (1:ℝ)/R i) := ⟨div_pos zero_lt_one (hR i)⟩
    have hlog := Real.log_nonneg hiL
    have hH : 0 ≤ H := mul_nonneg (by positivity) hlog
    have ha₀ : 0 ≤ a₀ i := by dsimp only [a₀]; positivity
    have hd₀ : 0 ≤ d₀ i := by dsimp only [d₀]; positivity
    let Kb := cutoffGreen m ((b i)^2) hm (pow_pos (hb i) 2)
    let X' := effectivePotential Kb ∘ (U₀ i).operator
    have hX : X i = X' := ordinaryEffectivePath_eq_atRadius hm (hr₀ i) (hb i) (U₀ i).operator (v i) rfl
    let αb := mul_pos hα (sq_pos_of_pos (hb i))
    let αv := mul_pos hα (cutoffTime_pos (hr₀ i) (v i))
    have hClock : cutoffTime (r₀ i) (v i) = (b i)^2 := cutoffTime_eq_clockRadius_sq (r₀ i) (v i)
    have hTest : physicalRelativeCumulant (μ₀ i) αv (fun _ : Fin 1 ↦ X i) physicalMeanEndpointOrder =
        physicalRelativeCumulant (μ₀ i) αb (fun _ : Fin 1 ↦ X') physicalMeanEndpointOrder := by
      unfold physicalRelativeCumulant
      rw [hX,physicalHeatCumulant_eq_of_time_eq (μ₀ i) αv αb (congrArg (α*·) hClock)]
    rw [hTest,hClock] at hiP
    obtain ⟨_,hRatio,hb₁,hπ,hTime,hPer⟩ := hiS
    have hMean₀ := hEarly φ (W i) (hr₀ i) (hε i) hBc (hR i) ha₀ hd₀ hH strength (Cterm i) (L i) (q₀ i)
      hRatio hb₁ hπ hTime hPer hiG hiM hiP x y
    let U' := physicalScreeningOnProduct m hm (U i) (q₀ i)
    let V := effectivePotential Kb ∘ U'.operator
    let F (ω : Ω i × (Fin (p i) → UnitTorusCandidate)) :=
      (R i)^6*(physicalHeatSmoothedKernel (hθ i) (V ω) (x,y)).re
    have hF : Measurable F := (Complex.continuous_re.measurable.comp
      ((innerSL ℂ (physicalHeatVector (hθ i) x)).measurable.comp
        (U'.measurable_effectiveAction m ((b i)^2) hm (pow_pos (hb i) 2) (physicalHeatVector (hθ i) y)).fst)).const_mul _
    let view := screeningPrefixView (Ω := Ω i) (hp i)
    have hView := measurePreserving_screeningPrefixView (P i) (L i) (hp i) (q i)
    have hY (ω : Ω i × (Fin (n i) → UnitTorusCandidate)) : Y i ω = V (view ω) := by
      change ordinaryEffectivePath hm (r₀ i) (physicalScreeningOnSchedulePrefix m hm (U i) (q i) (hp i)).operator
        (v i) ω = _
      rw [ordinaryEffectivePath_eq_atRadius hm (hr₀ i) (hb i) _ (v i) rfl]
      change effectivePotential Kb ((physicalScreeningOnSchedulePrefix m hm (U i) (q i) (hp i)).operator ω) = _
      rw [physicalScreeningOnSchedulePrefix_operator]
      rfl
    have hInt : M Y i x y = ∫ ω, F ω ∂(μ₀ i) := by
      have hMeas : AEStronglyMeasurable F ((μ i).map view) := by rw [hView.map_eq]; exact hF.aestronglyMeasurable
      have h := integral_map hView.measurable.aemeasurable hMeas
      rw [hView.map_eq] at h
      change (∫ ω, (R i)^6*(physicalHeatSmoothedKernel (hθ i) (Y i ω) (x,y)).re ∂(μ i)) = _
      simp_rw [hY]
      exact h.symm
    rw [hInt]
    exact hMean₀
  exact eventually_physicalPointMean_of_clock_bounds μ L z R θ profile hL hz hR hθ
    hstrength hC₀ hB hC hγ hN hF hk₀ (hScale.mono fun _ h ↦ h.1) hProfile Y Z hPoint hLate

end FixedMass
