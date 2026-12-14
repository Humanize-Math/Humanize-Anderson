import FixedMass.PhysicalInitialComparablePointMean
import FixedMass.PhysicalPointMeanClockBudget
import FixedMass.PhysicalNonlinearPrefix
import FixedMass.PhysicalThirdDefectCutoffRadius

/-! When there is no earlier scale in the mean comparison, its exact
microscopic mean and the comparable-scale increments supply the
small-threshold bound on the same marked sample. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass Topology InnerProductSpace

noncomputable section
namespace FixedMass

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 3000 in
theorem eventually_physicalInitialPointMean_of_late_bounds
    {I : Type*} {l : Filter I} {Ω : I → Type*} [∀ i, MeasurableSpace (Ω i)]
    (P : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (P i)]
    (φ : UnitTorusMollifier) (W : ∀ i, WhiteNoiseLaw (volume : Measure UnitTorus) (P i))
    {m δ α c A strength S C N F : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1/4)
    (hα : 0 < α) (hc : 0 < c) (hA : 0 < A) (hAC : A*c^2 ≤ 1/8)
    (hstrength : 0 < strength) (hS : 0 ≤ S) (hC : 0 ≤ C) (hN : 0 ≤ N) (hF : 0 ≤ F)
    {k₀ : ℕ} (hk₀ : 1 ≤ k₀)
    (ε z u Cterm : I → ℝ) (hε : ∀ i, 0 < ε i) (hε₁ : ∀ i, ε i < 1)
    (hL : Tendsto (fun i ↦ logCutoff (ε i)) l atTop) (hz : Tendsto z l (𝓝[>] (0:ℝ)))
    (n : I → ℕ) (q : ∀ i, Fin (n i) → ScreeningRadius) :
    let L (i : I) := logCutoff (ε i)
    let r₀ (i : I) := c*ε i
    let hr₀ (i : I) := mul_pos hc (hε i)
    let R (i : I) := Real.exp (u i)*r₀ i
    let hR (i : I) := mul_pos (Real.exp_pos (u i)) (hr₀ i)
    let θ (i : I) := α*(R i)^2
    let hθ (i : I) : 0 < θ i := mul_pos hα (sq_pos_of_pos (hR i))
    let μ (i : I) := physicalScreeningProductLaw (P i) (L i) (q i)
    let U (i : I) := clampedScreeningInitial hA.le strength (ε i) (Cterm i)
      (φ.sample (W i) (ε i)) (φ.measurable_sample (W i) (ε i))
    let X (i : I) := ordinaryEffectivePath hm (r₀ i)
      (physicalScreeningOnSchedulePrefix m hm (U i) (q i) (Nat.zero_le (n i))).operator 0
    let Z (i : I) := ordinaryEffectivePath hm (r₀ i) (physicalScreeningOnProduct m hm (U i) (q i)).operator (u i)
    let M (K : ∀ i, Ω i × (Fin (n i) → UnitTorusCandidate) → UnitTorusOperator) (i : I) (x y : UnitTorus) :=
      ∫ ω, (R i)^6*(physicalHeatSmoothedKernel (hθ i) (K i ω) (x,y)).re ∂(μ i)
    (∀ᶠ i in l, let r := r₀ i;
      ε i*(2*(φ.radius+3)) < 1 ∧ |Cterm i| * r^2 ≤ 1/8 ∧ r ≤ 1 ∧ 2*Real.pi*r ≤ 1 ∧
      2*(α*(R i)^2) ≤ 1 ∧ 2*(α*r^2) ≤ 1 ∧
      |Cterm i| * r^2 ≤ S*(coupling strength (ε i))^2 ∧ coupling strength (ε i) ≤ 1 ∧
      r ≤ R i ∧ R i ≤ 2*r ∧ roughThreshold strength (L i) k₀ ≤ z i) →
    (∀ᶠ i in l, ∀ᵐ ω ∂(P i), physicalScreeningGapAt m hm (hr₀ i) δ ((U i).operator ω)) →
    (∀ᶠ i in l, ∀ x y, |M Z i x y-M X i x y| ≤ N*C*((roughThreshold strength (L i) k₀)^2+(L i)⁻¹)) →
    ∀ᶠ i in l, ∀ x y, dist x y/R i ≤ F*(1+|Real.log (z i)|) →
      |∫ ω, (R i)^6*(1+dist x y/R i)^16*(physicalHeatSmoothedKernel (hθ i) (Z i ω) (x,y)).re ∂(μ i)| ≤ z i/4 := by
  intro L r₀ hr₀ R hR θ hθ μ U X Z M hScale hGap hLate
  obtain ⟨B,hB,hInit⟩ := φ.exists_abs_initialComparablePoint_mean_le hm hδ hδsmall hα hc hA hstrength hS
  obtain ⟨D,hD,hBudget⟩ := exists_physicalPointMean_clockBudget hstrength
    (show 0 ≤ (0:ℝ) from le_rfl) hB hC (show 0 < (2:ℝ) by norm_num) hN k₀ 0
  have hζ := hScale.mono fun _ h ↦ h.2.2.2.2.2.2.2.2.2.2
  have hSmall := eventually_physicalPointMean_log_le_threshold hstrength hF hD hk₀ L z hL hz hζ (max (8+0) (2*k₀))
  filter_upwards [hSmall,hScale,hGap,hLate,hL.eventually_ge_atTop (1:ℝ)] with i hi hiS hiG hiL hiOne
  intro x y hSep
  obtain ⟨hClear,hTerm,hr₁,hπ,hTime,ht₀,hTerm',hg,hrR,hR',_⟩ := hiS
  let V := effectivePotential (cutoffGreen m ((r₀ i)^2) hm (pow_pos (hr₀ i) 2)) ∘ (U i).operator
  let F₀ (ω : Ω i) := (R i)^6*(physicalHeatSmoothedKernel (hθ i) (V ω) (x,y)).re
  have hF₀ : Measurable F₀ := (Complex.continuous_re.measurable.comp
    ((innerSL ℂ (physicalHeatVector (hθ i) x)).measurable.comp
      ((U i).measurable_effectiveAction m ((r₀ i)^2) hm (pow_pos (hr₀ i) 2) (physicalHeatVector (hθ i) y)).fst)).const_mul _
  have hMP := measurePreserving_physicalScreeningProductLaw_fst (P i) (L i) (q i)
  have hX (p : Ω i × (Fin (n i) → UnitTorusCandidate)) : X i p = V p.1 := by
    change ordinaryEffectivePath hm (r₀ i)
      (physicalScreeningOnSchedulePrefix m hm (U i) (q i) (Nat.zero_le (n i))).operator 0 p = _
    have hClock : r₀ i = Real.exp 0*r₀ i := by rw [Real.exp_zero,one_mul]
    rw [ordinaryEffectivePath_eq_atRadius hm (hr₀ i) (hr₀ i) _ 0 hClock.symm]
    change effectivePotential _ ((physicalScreeningOnSchedulePrefix m hm (U i) (q i) (Nat.zero_le (n i))).operator p) = _
    rw [physicalScreeningOnSchedulePrefix_operator,physicalScreeningPrefixOperator_zero]
    rfl
  have hInt : M X i x y = ∫ ω, F₀ ω ∂(P i) := by
    have hMeas : AEStronglyMeasurable F₀ ((μ i).map Prod.fst) := by
      rw [hMP.map_eq]
      exact hF₀.aestronglyMeasurable
    have h := integral_map hMP.measurable.aemeasurable hMeas
    rw [hMP.map_eq] at h
    change (∫ ω, (R i)^6*(physicalHeatSmoothedKernel (hθ i) (X i ω) (x,y)).re ∂(μ i)) = _
    simp_rw [hX]
    exact h.symm
  have hMean : |M X i x y| ≤ B/L i := by
    rw [hInt]
    exact hInit (W i) (hε i) (hε₁ i) hClear hAC hTerm hr₁ hπ hTime ht₀ hTerm' hg (hR i) hrR hR' x y hiG
  have hLate' := hiL x y
  have hBound := (hBudget hiOne le_rfl (show (0:ℝ) ≤ 0*(1+Real.log (L i))^0/(L i) by simp)).2
  simp only [mul_zero,zero_add,show (2:ℝ)/2 = 1 by norm_num,one_mul,neg_mul,Real.exp_neg,
    Real.exp_log (zero_lt_one.trans_le hiOne)] at hBound
  have hAdd : |M Z i x y| ≤ |M X i x y|+|M Z i x y-M X i x y| := by
    refine (le_of_eq ?_).trans (abs_add _ _)
    congr 1
    ring
  have hU : |M Z i x y| ≤ D*(1+Real.log (L i))^(max (8+0) (2*k₀))/(L i) := by
    exact (hAdd.trans (add_le_add (by simpa only [div_eq_mul_inv] using hMean) hLate')).trans hBound
  let w := (1+dist x y/R i)^16
  have hd : 0 ≤ dist x y/R i := div_nonneg dist_nonneg (hR i).le
  have hw : 0 ≤ w := pow_nonneg (add_nonneg zero_le_one hd) _
  have hEq : (∫ ω, (R i)^6*w*(physicalHeatSmoothedKernel (hθ i) (Z i ω) (x,y)).re ∂(μ i)) =
      w*M Z i x y := by
    dsimp only [M]
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by ac_rfl)
  change |∫ ω, (R i)^6*w*(physicalHeatSmoothedKernel (hθ i) (Z i ω) (x,y)).re ∂(μ i)| ≤ _
  rw [hEq,abs_mul,abs_of_nonneg hw]
  exact (mul_le_mul_of_nonneg_left hU hw).trans (hi hd hSep)

end FixedMass
