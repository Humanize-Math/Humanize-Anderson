import FixedMass.PhysicalSmallThresholdGeometricWindows
import FixedMass.PhysicalOrdinaryReachedWindow

/-! The two point-window rates along an arbitrary sequence of reached
physical prefixes with a nonnegative midpoint clock. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass ENNReal Interval

noncomputable section
namespace FixedMass

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 3000 in
theorem exists_eventually_physicalSmallThreshold_window_rates
    {m δ α c A d a B H rate z₁ strength J : ℝ} (hm : 0 < m) (hδ : 0 < δ)
    (hα : 0 < α) (hα' : 2*α < 1) (hc : 0 < c) (hA : 0 ≤ A)
    (hd : 0 < d) (ha : 1 < a) (ha' : Real.log a ≤ Real.log (4/3)) (hB : 16 ≤ B) (hH : 0 ≤ H)
    (hrate : 0 < rate) (hz₁ : 0 < z₁) (hstrength : 0 < strength) (hJ : 0 < J)
    {k₀ : ℕ} (hk₀ : 1 ≤ k₀) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) :
    ∃ C D Btail Bmean : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ 0 < Btail ∧ 0 ≤ Bmean ∧
    ∀ {I : Type*} {l : Filter I} (ε z u counterterm : I → ℝ)
      (hε : ∀ i, 0 < ε i) (hL : Tendsto (fun i ↦ logCutoff (ε i)) l atTop)
      (N : I → ℕ) (q : ∀ i, Fin (N i) → ScreeningRadius),
    let L (i : I) := logCutoff (ε i)
    let r₀ (i : I) := c*ε i
    let hr₀ (i : I) := mul_pos hc (hε i)
    let r (i : I) (v : ℝ) := r₀ i*Real.exp v
    let R (i : I) := r i (u i)
    let hR (i : I) := mul_pos (hr₀ i) (Real.exp_pos (u i))
    let hθ (i : I) := mul_pos hα (sq_pos_of_pos (hR i))
    let ζ (i : I) := roughThreshold strength (L i) k₀
    let U (i : I) := clampedScreeningInitial hA strength (ε i) (counterterm i)
      (φ.sample W (ε i)) (φ.measurable_sample W (ε i))
    let μ (i : I) := physicalScreeningProductLaw P (L i) (q i)
    let t (j : ℕ) := (j:ℝ)*Real.log a
    let start (i : I) := max 0 (u i-20*Real.log (L i))
    let mid (i : I) := max 0 (physicalNonlinearPointSplitTime (u i))
    let ℓ (i : I) := screeningClockPrefixIndex t (N i) (start i)
    let j (i : I) := screeningClockPrefixIndex t (N i) (mid i)
    let hℓ (i : I) := screeningClockPrefixIndex_le t (N i) (start i)
    let hj (i : I) := screeningClockPrefixIndex_le t (N i) (mid i)
    let X (i : I) := ordinaryEffectivePath hm (r₀ i)
      (physicalScreeningOnSchedulePrefix m hm (U i) (q i) (hℓ i)).operator (start i)
    let Y (i : I) := ordinaryEffectivePath hm (r₀ i)
      (physicalScreeningOnSchedulePrefix m hm (U i) (q i) (hj i)).operator (mid i)
    let Z (i : I) := ordinaryEffectivePath hm (r₀ i) (physicalScreeningOnProduct m hm (U i) (q i)).operator (u i)
    let F (A₁ : ∀ i, Ω × (Fin (N i) → UnitTorusCandidate) → UnitTorusOperator)
        (i : I) (x y : UnitTorus) (p : Ω × (Fin (N i) → UnitTorusCandidate)) :=
      (R i)^6*(physicalHeatSmoothedKernel (hθ i) (A₁ i p) (x,y)).re
    let η (i : I) := r i (mid i)/R i
    let e (i : I) := j i-ℓ i
    let M := 1+|Real.log (1:ℝ)|+20+|Real.log strength|+1/2
    (∀ᶠ i in l, PhysicalOrdinaryReachedWindow P hm (hr₀ i) hα (L i) δ a B H (ε i*φ.radius)
      rate d 1 (ζ i) z₁ (u i) (U i) (q i)) →
    (∀ᶠ i in l, 0 < z i ∧ z i ≤ 1 ∧ ζ i ≤ z i ∧ ζ i ≤ z₁ ∧ 0 ≤ physicalNonlinearPointSplitTime (u i)) →
    ∀ᶠ i in l, 0 < η i ∧ η i ≤ 1 ∧ ((e i:ℝ)+1) ≤
      (2+(|Real.log (1:ℝ)|+20)/Real.log a)*(1+Real.log (L i)) ∧
      ∀ x y : UnitTorus,
      (μ i).real {p | 2*C*((((e i:ℕ):ℝ)+1)*(M*(1+Real.log (L i)))^4*(z i/Real.sqrt (L i))*
        (1+Real.log (L i))^(2*k₀)+(D+48*Real.exp 1)*(z i)^2*(η i)^2*
        (1+|Real.log (η i)|+|Real.log (z i)|)^4)
        < |centeredKernelStatistic (μ i) (F Y i x y) p-centeredKernelStatistic (μ i) (F X i x y) p|} ≤
          ((e i:ℝ)+1)*(8*Real.exp (-(J*L i*(z i)^2))) ∧
      (μ i).real {p | Btail*(z i)^2 <
        |centeredKernelStatistic (μ i) (F Z i x y) p-centeredKernelStatistic (μ i) (F Y i x y) p|} ≤
        (2+|Real.log (1/2)|/Real.log a)*(2*Real.exp (-(J*L i*(z i)^2))) ∧
      |(∫ p, F Z i x y p ∂(μ i))-(∫ p, F Y i x y p ∂(μ i))| ≤ Bmean*((ζ i)^2+(L i)⁻¹) := by
  obtain ⟨C,D,Btail,Bmean,hC,hD,hBtail,hBmean,hWindows⟩ :=
    eventually_physicalSmallThreshold_geometric_window_bounds
      (c := rate) (A := 1) hm hδ hα hα' hrate le_rfl hz₁ hstrength hJ hH hB hd ha ha' hk₀ φ W
  refine ⟨C,D,Btail,Bmean,hC,hD,hBtail,hBmean,?_⟩
  intro I l ε z u counterterm hε hL N q L r₀ hr₀ r R hR hθ ζ U μ t start mid ℓ j hℓ hj X Y Z F η e M hReach hScale
  filter_upwards [hL.eventually hWindows,hReach,hScale] with i h hW hs
  letI : Fact (0 < (1:ℝ)/R i) := ⟨one_div_pos.mpr (hR i)⟩
  have hPer := (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (show α ≤ 4*α by linarith only [hα]))
    (by norm_num : (0:ℝ)≤2)).trans hW.heat_periodic
  have hRead (x y : UnitTorus) := h (q i) (hr₀ i) (hε i) hA (counterterm i) hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1
    hW.clock_lower hW.clock_upper hs.2.2.2.2 hW.radius_le_half hW.radius_periodic hW.heat_time_small hPer
    hW.stage_geometry hW.input_reach hW.gap hW.rough hW.activation x y
  have h0 := hRead 0 0
  exact ⟨h0.1,h0.2.1,h0.2.2.1,fun x y ↦ (hRead x y).2.2.2⟩

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 3000 in
theorem exists_eventually_physicalSmallThreshold_window_rates_weak_cutoff
    {m δ α c A d a B H rate z₁ strength J K : ℝ} (hm : 0 < m) (hδ : 0 < δ)
    (hα : 0 < α) (hα' : 2*α < 1) (hc : 0 < c) (hA : 0 ≤ A)
    (hd : 0 < d) (ha : 1 < a) (ha' : Real.log a ≤ Real.log (4/3)) (hB : 16 ≤ B) (hH : 0 ≤ H)
    (hrate : 0 < rate) (hz₁ : 0 < z₁) (hstrength : 0 < strength) (hJ : 0 < J) (hK : 1 ≤ K)
    {k₀ : ℕ} (hk₀ : 1 ≤ k₀) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) :
    ∃ C D Btail Bmean : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ 0 < Btail ∧ 0 ≤ Bmean ∧
    ∀ {I : Type*} {l : Filter I} (ε z u counterterm : I → ℝ)
      (hε : ∀ i, 0 < ε i) (hL : Tendsto (fun i ↦ logCutoff (ε i)) l atTop)
      (N : I → ℕ) (q : ∀ i, Fin (N i) → ScreeningRadius),
    let L (i : I) := logCutoff (ε i)
    let r₀ (i : I) := c*ε i
    let hr₀ (i : I) := mul_pos hc (hε i)
    let r (i : I) (v : ℝ) := r₀ i*Real.exp v
    let R (i : I) := r i (u i)
    let hR (i : I) := mul_pos (hr₀ i) (Real.exp_pos (u i))
    let hθ (i : I) := mul_pos hα (sq_pos_of_pos (hR i))
    let ζ (i : I) := roughThreshold strength (L i) k₀
    let U (i : I) := clampedScreeningInitial hA strength (ε i) (counterterm i)
      (φ.sample W (ε i)) (φ.measurable_sample W (ε i))
    let μ (i : I) := physicalScreeningProductLaw P (L i) (q i)
    let t (j : ℕ) := (j:ℝ)*Real.log a
    let start (i : I) := max 0 (u i-20*Real.log (L i))
    let mid (i : I) := max 0 (physicalNonlinearPointSplitTime (u i))
    let ℓ (i : I) := screeningClockPrefixIndex t (N i) (start i)
    let j (i : I) := screeningClockPrefixIndex t (N i) (mid i)
    let hℓ (i : I) := screeningClockPrefixIndex_le t (N i) (start i)
    let hj (i : I) := screeningClockPrefixIndex_le t (N i) (mid i)
    let X (i : I) := ordinaryEffectivePath hm (r₀ i)
      (physicalScreeningOnSchedulePrefix m hm (U i) (q i) (hℓ i)).operator (start i)
    let Y (i : I) := ordinaryEffectivePath hm (r₀ i)
      (physicalScreeningOnSchedulePrefix m hm (U i) (q i) (hj i)).operator (mid i)
    let Z (i : I) := ordinaryEffectivePath hm (r₀ i) (physicalScreeningOnProduct m hm (U i) (q i)).operator (u i)
    let F (A₁ : ∀ i, Ω × (Fin (N i) → UnitTorusCandidate) → UnitTorusOperator)
        (i : I) (x y : UnitTorus) (p : Ω × (Fin (N i) → UnitTorusCandidate)) :=
      (R i)^6*(physicalHeatSmoothedKernel (hθ i) (A₁ i p) (x,y)).re
    let η (i : I) := r i (mid i)/R i
    let e (i : I) := j i-ℓ i
    let M := 1+|Real.log (1:ℝ)|+20+|Real.log strength|+1/2
    (∀ᶠ i in l, PhysicalOrdinaryReachedWindow P hm (hr₀ i) hα (L i) δ a B H (ε i*φ.radius)
      rate d 1 (K*ζ i) z₁ (u i) (U i) (q i)) →
    (∀ᶠ i in l, PhysicalOrdinaryPastRough P hm (hr₀ i) hα (L i) a rate 1 (ζ i) z₁ (U i) (q i)) →
    (∀ᶠ i in l, 0 < z i ∧ z i ≤ 1 ∧ ζ i ≤ z i ∧ K*ζ i ≤ z₁ ∧ 0 ≤ physicalNonlinearPointSplitTime (u i)) →
    ∀ᶠ i in l, 0 < η i ∧ η i ≤ 1 ∧ ((e i:ℝ)+1) ≤
      (2+(|Real.log (1:ℝ)|+20)/Real.log a)*(1+Real.log (L i)) ∧
      ∀ x y : UnitTorus,
      (μ i).real {p | 2*C*((((e i:ℕ):ℝ)+1)*(M*(1+Real.log (L i)))^4*(z i/Real.sqrt (L i))*
        (1+Real.log (L i))^(2*k₀)+(D+48*Real.exp 1)*(z i)^2*(η i)^2*
        (1+|Real.log (η i)|+|Real.log (z i)|)^4)
        < |centeredKernelStatistic (μ i) (F Y i x y) p-centeredKernelStatistic (μ i) (F X i x y) p|} ≤
          ((e i:ℝ)+1)*(8*Real.exp (-(J*L i*(z i)^2))) ∧
      (μ i).real {p | Btail*(z i)^2 <
        |centeredKernelStatistic (μ i) (F Z i x y) p-centeredKernelStatistic (μ i) (F Y i x y) p|} ≤
        (2+|Real.log (1/2)|/Real.log a)*(2*Real.exp (-(J*L i*(z i)^2))) ∧
      |(∫ p, F Z i x y p ∂(μ i))-(∫ p, F Y i x y p ∂(μ i))| ≤ Bmean*((ζ i)^2+(L i)⁻¹) := by
  obtain ⟨C,D,Btail,Bmean,hC,hD,hBtail,hBmean,hWindows⟩ :=
    eventually_physicalSmallThreshold_geometric_window_bounds_weak_cutoff
      (c := rate) (A := 1) hm hδ hα hα' hrate le_rfl hz₁ hstrength hJ hH hB hd hK ha ha' hk₀ φ W
  refine ⟨C,D,Btail,Bmean,hC,hD,hBtail,hBmean,?_⟩
  intro I l ε z u counterterm hε hL N q L r₀ hr₀ r R hR hθ ζ U μ t start mid ℓ j hℓ hj X Y Z F η e M hReach hPast hScale
  filter_upwards [hL.eventually hWindows,hReach,hPast,hScale] with i h hW hP hs
  letI : Fact (0 < (1:ℝ)/R i) := ⟨one_div_pos.mpr (hR i)⟩
  have hPer := (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (show α ≤ 4*α by linarith only [hα]))
    (by norm_num : (0:ℝ)≤2)).trans hW.heat_periodic
  have hRead (x y : UnitTorus) := h (q i) (hr₀ i) (hε i) hA (counterterm i) hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1
    hW.clock_lower hW.clock_upper hs.2.2.2.2 hW.radius_le_half hW.radius_periodic hW.heat_time_small hPer
    hW.stage_geometry hW.input_reach hW.gap hP hW.rough hW.activation x y
  have h0 := hRead 0 0
  exact ⟨h0.1,h0.2.1,h0.2.2.1,fun x y ↦ (hRead x y).2.2.2⟩

end FixedMass
