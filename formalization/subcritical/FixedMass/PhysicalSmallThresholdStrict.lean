import FixedMass.PhysicalSmallThresholdActualNet
import FixedMass.PhysicalSmallThresholdRoughNet

/-! Strict rough improvement from the three actual pointwise terms.
Only the near pairs enter the finite union. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass ENNReal

noncomputable section
namespace FixedMass

set_option maxHeartbeats 2300000 in
theorem exists_eventually_physicalSmallThreshold_strict_of_point_bounds_with_margin
    {m δ α strength : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hstrength : 0 < strength) :
    ∃ B > 0, ∀ {I : Type*} {l : Filter I} {Ω : I → Type*} [∀ i, MeasurableSpace (Ω i)]
      (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
      (U : ∀ i, ScreeningPotentialSection (Ω i))
      (L r z : I → ℝ) (hL : Tendsto L l atTop) (hr : ∀ i, 0 < r i) {k₀ : ℕ} (hk₀ : 1 ≤ k₀)
      (hScale : ∀ᶠ i in l, r i ≤ 1 ∧ 2*Real.pi*r i ≤ 1 ∧ 4*(α*(r i)^2) ≤ 1 ∧
        2*Real.sqrt (2*α) ≤ 1/r i ∧ 0 < z i ∧ roughThreshold strength (L i) k₀ ≤ z i ∧ z i ≤ 1)
      (hGap : ∀ᶠ i in l, ∀ᵐ ω ∂(μ i), physicalScreeningGapAt m hm (hr i) δ ((U i).operator ω))
      (X : ∀ i, UnitTorus → UnitTorus → Ω i → ℝ)
      {c a b K : ℝ} (hc : 0 < c) (hca : c < a) (hcb : c < b) (hK : 0 ≤ K) (p : ℕ),
      let ht (i : I) := mul_pos hα (sq_pos_of_pos (hr i))
      let V (i : I) (ω : Ω i) :=
        effectivePotential (cutoffGreen m ((r i)^2) hm (pow_pos (hr i) 2)) ((U i).operator ω)
      let F (i : I) (x y : UnitTorus) (ω : Ω i) :=
        (r i)^6*(1+dist x y/r i)^16*(physicalHeatSmoothedKernel (ht i) (V i ω) (x,y)).re
      (∀ᶠ i in l, ∀ x y : UnitTorus, dist x y/r i ≤ (B+2)*(1+|Real.log (z i)|) →
        |∫ ω, F i x y ω ∂(μ i)| ≤ z i/4) →
      (∀ᶠ i in l, ∀ x y : UnitTorus, dist x y/r i ≤ (B+2)*(1+|Real.log (z i)|) →
        (μ i).real {ω | z i/4 < |X i x y ω|} ≤ 2*Real.exp (-(a*L i*(z i)^2))) →
      (∀ᶠ i in l, ∀ x y : UnitTorus, dist x y/r i ≤ (B+2)*(1+|Real.log (z i)|) →
        (μ i).real {ω | z i/4 < |centeredKernelStatistic (μ i) (F i x y) ω-X i x y ω|} ≤
          K*(L i)^p*Real.exp (-(b*L i*(z i)^2))) →
      ∀ᶠ i in l, ∀ o : UnitTorus,
        (μ i).real (physicalRoughKernelGood (ht i) (r i) (7*z i/8) (V i) o)ᶜ <
          Real.exp (-(c*L i*(z i)^2)) := by
  obtain ⟨B,hB,hNet⟩ := exists_measure_physicalSmallThresholdRough_le_of_net_with_error hm hδ hα
  obtain ⟨G,hG,hGrid⟩ := eventually_exists_physicalSmallThreshold_actual_anchoredNet hm hδ hα hB.le hstrength
    (show (0:ℝ) < 1/8 by norm_num)
  refine ⟨B,hB,?_⟩
  intro I l Ω _ μ _ U L r z hL hr k₀ hk₀ hScale hGap X c a b K hc hca hcb hK p ht V F hMean hLin hRem
  have hK₀ : 0 ≤ G*(K+2) := mul_nonneg hG (by positivity)
  have hAbsorb := hL.eventually (eventually_physicalSmallThreshold_net_error_lt_rough hstrength
    hc hca hcb hK₀ (32+p))
  filter_upwards [hL.eventually hGrid,hAbsorb,hL.eventually_ge_atTop (1:ℝ),
    hScale,hGap,hMean,hLin,hRem] with i hiGrid hiAbs hiL hiSc hiGap hiMean hiLin hiRem
  intro o
  obtain ⟨hr₁,hπ,hTime,hPeriod,hz,hCut,hz₁⟩ := hiSc
  obtain ⟨J,inst,x,y,hCard,hNear,_,hNet'⟩ := hiGrid (hr i) hr₁ hπ hTime hPeriod hk₀ hCut hz₁ o
  letI : Fintype J := inst
  let A := Real.exp (-(a*L i*(z i)^2))
  let D := Real.exp (-(b*L i*(z i)^2))
  have hBound := hNet (μ i) (hr i) hr₁ hπ hTime hz hz₁ (show 0 ≤ z i/8 by positivity) (U i) o x y hiGap
    (hiGap.mono (fun ω hω ↦ by
      simpa only [show (1/8:ℝ)*z i = z i/8 by ring] using hNet' (U i) ω (hr i) hω))
    (fun j ↦ hiMean (x j) (y j) (hNear j))
    (fun j ↦ X i (x j) (y j)) (2*A) (K*(L i)^p*D)
    (fun j ↦ hiLin (x j) (y j) (hNear j)) (fun j ↦ hiRem (x j) (y j) (hNear j))
  have hL₀ : 0 ≤ L i := zero_le_one.trans hiL
  have hLp : 1 ≤ (L i)^p := one_le_pow₀ hiL
  have hC1 : 2 ≤ (K+2)*(L i)^p :=
    (le_add_of_nonneg_left hK).trans (le_mul_of_one_le_right (by positivity) hLp)
  have hC2 : K*(L i)^p ≤ (K+2)*(L i)^p :=
    mul_le_mul_of_nonneg_right (by linarith only [hK]) (pow_nonneg hL₀ _)
  have hUp : (Fintype.card J:ℝ)*(2*A+K*(L i)^p*D) ≤ (G*(K+2)*(L i)^(32+p))*(A+D) := by
    calc
      _ ≤ (Fintype.card J:ℝ)*(((K+2)*(L i)^p)*A+((K+2)*(L i)^p)*D) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_right hC1 (Real.exp_nonneg _))
            (mul_le_mul_of_nonneg_right hC2 (Real.exp_nonneg _))) (Nat.cast_nonneg _)
      _ ≤ (G*(L i)^32)*(((K+2)*(L i)^p)*A+((K+2)*(L i)^p)*D) :=
        mul_le_mul_of_nonneg_right hCard (by positivity)
      _ = _ := by
        rw [pow_add]
        generalize (L i)^32 = R
        generalize (L i)^p = S
        ring
  have hEq : 3*z i/4+z i/8=7*z i/8 := by ring
  simpa only [hEq] using hBound.trans_lt (hUp.trans_lt (hiAbs hk₀ hCut le_rfl))

set_option maxHeartbeats 1500000 in
theorem exists_eventually_physicalSmallThreshold_strict_of_point_bounds
    {m δ α strength : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hstrength : 0 < strength) :
    ∃ B > 0, ∀ {I : Type*} {l : Filter I} {Ω : I → Type*} [∀ i, MeasurableSpace (Ω i)]
      (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
      (U : ∀ i, ScreeningPotentialSection (Ω i))
      (L r z : I → ℝ) (hL : Tendsto L l atTop) (hr : ∀ i, 0 < r i) {k₀ : ℕ} (hk₀ : 1 ≤ k₀)
      (hScale : ∀ᶠ i in l, r i ≤ 1 ∧ 2*Real.pi*r i ≤ 1 ∧ 4*(α*(r i)^2) ≤ 1 ∧
        2*Real.sqrt (2*α) ≤ 1/r i ∧ 0 < z i ∧ roughThreshold strength (L i) k₀ ≤ z i ∧ z i ≤ 1)
      (hGap : ∀ᶠ i in l, ∀ᵐ ω ∂(μ i), physicalScreeningGapAt m hm (hr i) δ ((U i).operator ω))
      (X : ∀ i, UnitTorus → UnitTorus → Ω i → ℝ)
      {c a b K : ℝ} (hc : 0 < c) (hca : c < a) (hcb : c < b) (hK : 0 ≤ K) (p : ℕ),
      let ht (i : I) := mul_pos hα (sq_pos_of_pos (hr i))
      let V (i : I) (ω : Ω i) :=
        effectivePotential (cutoffGreen m ((r i)^2) hm (pow_pos (hr i) 2)) ((U i).operator ω)
      let F (i : I) (x y : UnitTorus) (ω : Ω i) :=
        (r i)^6*(1+dist x y/r i)^16*(physicalHeatSmoothedKernel (ht i) (V i ω) (x,y)).re
      (∀ᶠ i in l, ∀ x y : UnitTorus, dist x y/r i ≤ (B+2)*(1+|Real.log (z i)|) →
        |∫ ω, F i x y ω ∂(μ i)| ≤ z i/4) →
      (∀ᶠ i in l, ∀ x y : UnitTorus, dist x y/r i ≤ (B+2)*(1+|Real.log (z i)|) →
        (μ i).real {ω | z i/4 < |X i x y ω|} ≤ 2*Real.exp (-(a*L i*(z i)^2))) →
      (∀ᶠ i in l, ∀ x y : UnitTorus, dist x y/r i ≤ (B+2)*(1+|Real.log (z i)|) →
        (μ i).real {ω | z i/4 < |centeredKernelStatistic (μ i) (F i x y) ω-X i x y ω|} ≤
          K*(L i)^p*Real.exp (-(b*L i*(z i)^2))) →
      ∀ᶠ i in l, ∀ o : UnitTorus,
        (μ i).real (physicalRoughKernelGood (ht i) (r i) (z i) (V i) o)ᶜ <
          Real.exp (-(c*L i*(z i)^2)) := by
  obtain ⟨B,hB,hMain⟩ := exists_eventually_physicalSmallThreshold_strict_of_point_bounds_with_margin hm hδ hα hstrength
  refine ⟨B,hB,?_⟩
  intro I l Ω _ μ _ U L r z hL hr k₀ hk₀ hScale hGap X c a b K hc hca hcb hK p ht V F hMean hLin hRem
  filter_upwards [hScale,hMain μ U L r z hL hr hk₀ hScale hGap X hc hca hcb hK p hMean hLin hRem] with i hi h
  intro o
  have hz : 0 < z i := hi.2.2.2.2.1
  exact (measureReal_physicalRoughKernelBad_antitone (μ i) (ht i) (V i) o
    (show 7*z i/8 ≤ z i by linarith only [hz])).trans_lt (h o)

end FixedMass
