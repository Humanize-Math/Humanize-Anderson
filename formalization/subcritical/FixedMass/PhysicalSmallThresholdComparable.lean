import FixedMass.PhysicalOrdinaryReachedWindow
import FixedMass.PhysicalSmallThresholdWeakCutoff
import FixedMass.PhysicalSmallThresholdGaussian
import FixedMass.PhysicalPointMeanInitialClock
import FixedMass.PhysicalGaussianComparableSplitRemainder
import FixedMass.PhysicalSmallThresholdPointIdentities
import FixedMass.PhysicalMeanPieceContinuity

/-! Strict ordinary improvement as the observed threshold tends to zero
while the final heat radius stays below the midpoint cutoff. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass ENNReal Interval Topology

noncomputable section
namespace FixedMass

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3000 in
theorem exists_eventually_physicalSmallThreshold_comparable_strict_with_margin_uniform
    {m δ α c A d a B H z₁ strength : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1/4)
    (hα : 0 < α) (hα' : 2*α < 1) (hc : 0 < c) (hA : 0 < A) (hSize : A*c^2 ≤ 1/8)
    (hd : 0 < d) (ha : 1 < a) (ha' : Real.log a ≤ 1) (hB : 16 ≤ B) (hz₁ : 0 < z₁)
    (hstrength : 0 < strength) {k₀ : ℕ} (hk₀ : 1 ≤ k₀) :
    ∃ c₁ > 0, ∀ {S K rate tailRate : ℝ}, 0 ≤ S → 1 ≤ K → 0 < rate → rate ≤ c₁ → 0 < tailRate →
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {I : Type*} {l : Filter I} (ε z u counterterm : I → ℝ)
      (hε : ∀ i, 0 < ε i) (hε₁ : ∀ i, ε i < 1)
      (hL : Tendsto (fun i ↦ logCutoff (ε i)) l atTop) (hz : Tendsto z l (𝓝[>] (0:ℝ)))
      (N : I → ℕ) (q : ∀ i, Fin (N i) → ScreeningRadius),
    let L (i : I) := logCutoff (ε i)
    let r₀ (i : I) := c*ε i
    let hr₀ (i : I) := mul_pos hc (hε i)
    let R (i : I) := r₀ i*Real.exp (u i)
    let hR (i : I) := mul_pos (hr₀ i) (Real.exp_pos (u i))
    let hθ (i : I) := mul_pos hα (sq_pos_of_pos (hR i))
    let ζ (i : I) := roughThreshold strength (L i) k₀
    let U (i : I) := clampedScreeningInitial hA.le strength (ε i) (counterterm i)
      (φ.sample W (ε i)) (φ.measurable_sample W (ε i))
    let μ (i : I) := physicalScreeningProductLaw P (L i) (q i)
    let V (i : I) := fun p ↦ effectivePotential (cutoffGreen m ((R i)^2) hm (pow_pos (hR i) 2))
      ((physicalScreeningOnProduct m hm (U i) (q i)).operator p)
    (∀ᶠ i in l, PhysicalOrdinaryReachedWindow P hm (hr₀ i) hα (L i) δ a B H (ε i*φ.radius)
      tailRate d 1 (K*ζ i) z₁ (u i) (U i) (q i)) →
    (∀ᶠ i in l, ε i*(2*(φ.radius+3)) < 1 ∧ |counterterm i| * (r₀ i)^2 ≤ 1/8 ∧
      |counterterm i| * (r₀ i)^2 ≤ S*coupling strength (ε i)^2 ∧ coupling strength (ε i) ≤ 1 ∧
      ζ i ≤ z i ∧ K*ζ i ≤ z₁ ∧ z i ≤ 1 ∧ physicalNonlinearPointSplitTime (u i) ≤ 0) →
    ∀ᶠ i in l, ∀ o : UnitTorus,
      (μ i).real (physicalRoughKernelGood (hθ i) (R i) (7*z i/8) (V i) o)ᶜ < Real.exp (-(rate*L i*(z i)^2)) := by
  obtain ⟨Bnear,hBnear,c₁,hc₁,hStrict⟩ := exists_eventually_physicalSmallThreshold_gaussian_strict_uniform_with_margin
    hm hδ hα hstrength (b := 1) zero_lt_one hk₀
  refine ⟨c₁,hc₁,?_⟩
  intro S K rate tailRate hS hK hrate hrate' hTailRate Ω _ P _ φ W I l ε z u counterterm hε hε₁ hL hz N q
    L r₀ hr₀ R hR hθ ζ U μ V hWin hData
  obtain ⟨D,M,hD,hM,hLate⟩ := exists_physicalLateGeometricPoint_bounds_at_index
    (c := tailRate) (A := 1) (J := 1) hm hδ hα hα' hTailRate le_rfl hz₁ hB hd zero_lt_one ha ha'
  let E := (2+|Real.log (1/2)|/Real.log a)*2
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  have hD' : 0 ≤ D*K^2 := mul_nonneg hD.le (sq_nonneg _)
  have hM' : 0 ≤ M*K^2 := mul_nonneg hM (sq_nonneg _)
  have hE : 0 ≤ E := by
    have h := div_nonneg (abs_nonneg (Real.log (1/2))) (Real.log_pos ha).le
    dsimp only [E]
    positivity
  have hBnear' : 0 ≤ Bnear+2 := by positivity
  let X (i : I) := ordinaryEffectivePath hm (r₀ i)
    (physicalScreeningOnSchedulePrefix m hm (U i) (q i) (Nat.zero_le (N i))).operator 0
  let Z (i : I) := ordinaryEffectivePath hm (r₀ i) (physicalScreeningOnProduct m hm (U i) (q i)).operator (u i)
  have hZ (i : I) : Z i = V i := ordinaryEffectivePath_eq_atRadius hm (hr₀ i) (hR i) _ _ (mul_comm _ _)
  let F (A₁ : ∀ i, Ω × (Fin (N i) → UnitTorusCandidate) → UnitTorusOperator)
      (i : I) (x y : UnitTorus) (p : Ω × (Fin (N i) → UnitTorusCandidate)) :=
    (R i)^6*(physicalHeatSmoothedKernel (hθ i) (A₁ i p) (x,y)).re
  have hLz := hL.eventually (eventually_roughThreshold_large_deviation_scale hstrength hk₀)
  have hLate' : ∀ᶠ i in l, ∀ x y,
      (μ i).real {p | (D*K^2)*(z i)^2 <
        |centeredKernelStatistic (μ i) (F Z i x y) p-centeredKernelStatistic (μ i) (F X i x y) p|} ≤
        E*Real.exp (-(1*L i*(z i)^2)) ∧
      |(∫ p, F Z i x y p ∂(μ i))-(∫ p, F X i x y p ∂(μ i))| ≤ (M*K^2)*((ζ i)^2+(L i)⁻¹) := by
    filter_upwards [hWin,hData,hLz,hz self_mem_nhdsWithin,hL.eventually_ge_atTop (1:ℝ)] with
      i hW hD' hDev hz₀ hLi
    intro x y
    have ht₀ : (0:ℝ) ≤ u i := (mul_nonneg (Nat.cast_nonneg (N i)) (Real.log_pos ha).le).trans hW.clock_lower
    have hζ : 0 ≤ ζ i := by
      change 0 ≤ strength*(L i)^(-(1:ℝ)/2)*(1+Real.log (L i))^k₀
      exact mul_nonneg (mul_nonneg hstrength.le (Real.rpow_nonneg (zero_le_one.trans hLi) _))
        (pow_nonneg (add_nonneg zero_le_one (Real.log_nonneg hLi)) _)
    have hL₀ : 0 ≤ L i := zero_le_one.trans hLi
    have hζz : ζ i ≤ z i := hD'.2.2.2.2.1
    have hDev' : 1 ≤ L i*(K*z i)^2 := (hDev hζz).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hz₀.le (le_mul_of_one_le_left hz₀.le hK) 2) hL₀)
    have h := hLate φ W (Nat.zero_le (N i)) (q i) (hr₀ i) hA.le (hε i) strength (counterterm i)
      hLi (mul_nonneg hK₀.le hζ) hD'.2.2.2.2.2.1 (mul_pos hK₀ hz₀)
      (mul_le_mul_of_nonneg_left hζz hK₀.le) hDev'
      (by norm_num) (by simpa only [Nat.zero_add,Nat.cast_one,one_mul] using (Real.log_pos ha).le)
      ⟨hD'.2.2.2.2.2.2.2,ht₀⟩ hW.clock_lower hW.clock_upper hW.radius_le_half hW.radius_periodic
      hW.heat_time_small hW.stage_geometry hW.gap hW.rough hW.activation x y
    constructor
    · have hFactor : 0 ≤ 2+|Real.log (1/2)|/Real.log a := add_nonneg (by norm_num)
        (div_nonneg (abs_nonneg _) (Real.log_pos ha).le)
      exact (measureReal_late_point_tail_of_weak_cutoff hFactor zero_le_one hL₀ hK hz₀.le h.1).trans_eq
        (by dsimp only [E]; rw [← mul_assoc])
    · exact abs_late_mean_of_weak_cutoff hM hK hL₀ h.2
  have hRad : ∀ᶠ i in l, r₀ i ≤ R i ∧ R i ≤ 2*r₀ i := by
    filter_upwards [hWin,hData,hL.eventually_ge_atTop (2:ℝ)] with i hW hD' hLi
    obtain ⟨_,_,_,_,_,_,_,_,_,_,hComp⟩ := physicalSmallThresholdClocks_bounds ha hLi (hr₀ i)
      hW.clock_lower hW.clock_upper
    have hT₀ : (0:ℝ) ≤ u i := (mul_nonneg (Nat.cast_nonneg (N i)) (Real.log_pos ha).le).trans hW.clock_lower
    exact ⟨le_mul_of_one_le_right (hr₀ i).le (Real.one_le_exp_iff.mpr hT₀),
      (hComp hD'.2.2.2.2.2.2.2).2.2⟩
  have hInit : ∀ᶠ i in l, ∀ᵐ ω ∂P, physicalScreeningGapAt m hm (hr₀ i) δ ((U i).operator ω) := by
    filter_upwards [hData] with i h
    apply ae_of_all
    intro ω
    have hG := physicalScreeningGapAt_of_initial_clamp (δ := δ) (strength := strength)
      hm hA.le (hε i) hc hδsmall hSize h.2.1
      (φ.sample W (ε i) ω)
    change physicalScreeningGapAt m hm (hr₀ i) δ ((U i).operator ω)
    rw [clampedScreeningInitial_operator_eq hA.le strength (ε i) (counterterm i)
      (φ.sample W (ε i)) (φ.measurable_sample W (ε i)) ω]
    exact physicalScreeningGapAt_between hm (hr₀ i) (hr₀ i) hδ le_rfl
      (le_mul_of_one_le_left (sq_nonneg _) (by linarith only [hδ])) _ hG
  have hGap : ∀ᶠ i in l, ∀ᵐ p ∂(μ i), physicalScreeningGapAt m hm (hR i) δ
      ((physicalScreeningOnProduct m hm (U i) (q i)).operator p) := by
    filter_upwards [hWin] with i h
    refine physicalScreeningGapAt_raw_ae_of_valid (P := P) (L i) m hm (q i) (U i) (hR i) ?_
    have hQ : q i ∘ Fin.castLE (le_refl (N i)) = q i := by
      funext j
      exact congrArg (q i) (Fin.ext rfl)
    have hT : u i ∈ Icc ((N i:ℝ)*Real.log a)
      (if N i=N i then u i else ((N i+1:ℕ):ℝ)*Real.log a) := ⟨h.clock_lower,by rw [if_pos rfl]⟩
    have hv := h.gap (N i) le_rfl (u i) hT
    rwa [hQ] at hv
  have hMeanSc : ∀ᶠ i in l, ε i*(2*(φ.radius+3)) < 1 ∧ |counterterm i| * (r₀ i)^2 ≤ 1/8 ∧
      r₀ i ≤ 1 ∧ 2*Real.pi*(r₀ i) ≤ 1 ∧ 2*(α*(R i)^2) ≤ 1 ∧ 2*(α*(r₀ i)^2) ≤ 1 ∧
      |counterterm i| * (r₀ i)^2 ≤ S*coupling strength (ε i)^2 ∧ coupling strength (ε i) ≤ 1 ∧
      r₀ i ≤ R i ∧ R i ≤ 2*r₀ i ∧ ζ i ≤ z i := by
    filter_upwards [hData,hWin,hRad] with i hi hw hr
    have hRtime : 2*(α*(R i)^2) ≤ 1 :=
      (mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ)≤4) (mul_nonneg hα.le (sq_nonneg _))).trans hw.heat_time_small
    have hrTime := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hr₀ i).le hr.1 2) hα.le) (by norm_num : (0:ℝ)≤2)).trans hRtime
    exact ⟨hi.1,hi.2.1,hr.1.trans (hw.radius_le_half.trans (by norm_num)),
      (mul_le_mul_of_nonneg_left hr.1 (by positivity)).trans hw.radius_periodic,hRtime,hrTime,
      hi.2.2.1,hi.2.2.2.1,hr.1,hr.2,hi.2.2.2.2.1⟩
  have hRComm (i : I) : Real.exp (u i)*(c*ε i) = R i := mul_comm _ _
  have hMean := eventually_physicalInitialPointMean_of_late_bounds (fun _ : I ↦ P) φ (fun _ ↦ W)
    hm hδ hδsmall hα hc hA hSize hstrength hS hM' (N := 1) zero_le_one hBnear' hk₀
    ε z u counterterm hε hε₁ hL hz N q
  have hMean' := hMean (by simpa only [hRComm] using hMeanSc) hInit
    (by simpa only [hRComm,one_mul,F] using hLate'.mono (fun _ hi x y ↦ (hi x y).2))
  have hRemSc : ∀ᶠ i in l, ε i*(2*(φ.radius+3)) < 1 ∧ |counterterm i| * (r₀ i)^2 ≤ 1/8 ∧
      r₀ i ≤ 1 ∧ 2*Real.pi*(r₀ i) ≤ 1 ∧ α*(R i)^2 ≤ 1 ∧ 2*(α*(r₀ i)^2) ≤ 1 ∧
      |counterterm i| * (r₀ i)^2 ≤ S*coupling strength (ε i)^2 ∧ coupling strength (ε i) ≤ 1 ∧
      r₀ i ≤ R i ∧ R i ≤ 2*r₀ i ∧ 1 ≤ (L i)*(z i)^2 ∧ ζ i ≤ z i := by
    filter_upwards [hMeanSc,hLz] with i h hDev
    have hTime := (le_mul_of_one_le_left (mul_nonneg hα.le (sq_nonneg (R i))) (by norm_num : (1:ℝ)≤2)).trans h.2.2.2.2.1
    exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,hTime,h.2.2.2.2.2.1,h.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.1,
      hDev h.2.2.2.2.2.2.2.2.2.2,h.2.2.2.2.2.2.2.2.2.2⟩
  obtain ⟨_,_,hRem⟩ := φ.exists_eventually_gaussianComparableSplit_remainder_rate hm hδ hδsmall
    hα hc hA zero_lt_one hstrength hS hBnear' hD' hE
  have hRem' := hRem (fun _ : I ↦ P) (fun _ ↦ W) ε R z counterterm hε hε₁ hR hL hz hk₀ hSize hRemSc
    N q Z hInit (hLate'.mono (fun _ h x y ↦ (h x y).1))
  have hSc : ∀ᶠ i in l, R i ≤ 1 ∧ 2*Real.pi*R i ≤ 1 ∧ 4*(α*(R i)^2) ≤ 1 ∧
      2*Real.sqrt (2*α) ≤ 1/R i ∧ 0 < ε i ∧ ε i < 1 ∧ 0 < z i ∧ ζ i ≤ z i ∧ z i ≤ 1 := by
    filter_upwards [hWin,hData,hz self_mem_nhdsWithin] with i hW hi hz₀
    have hPer' := (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (show 2*α ≤ 4*α by linarith only [hα]))
      (by norm_num : (0:ℝ)≤2)).trans hW.heat_periodic
    exact ⟨hW.radius_le_half.trans (by norm_num),hW.radius_periodic,hW.heat_time_small,hPer',hε i,hε₁ i,
      hz₀,hi.2.2.2.2.1,hi.2.2.2.2.2.2.1⟩
  refine hStrict φ W ε R (fun _ ↦ A) counterterm z hL hR (fun _ ↦ hA.le) hSc N q
    (K := 2+E) (by positivity) 0 hrate hrate' hGap ?_ ?_
  · filter_upwards [hMean'] with i hi
    intro x y hxy
    simp only [hRComm i] at hi
    have h := hi x y hxy
    change |∫ p, (R i)^6*(1+dist x y/R i)^16*(physicalHeatSmoothedKernel (hθ i) (Z i p) (x,y)).re ∂(μ i)|
      ≤ z i/4 at h
    rw [hZ i] at h
    exact h
  · filter_upwards [hRem'] with i hi
    intro x y hxy
    let w := (1+dist x y/R i)^16
    have hF : (fun p ↦ w*F Z i x y p) = (fun p ↦
        (R i)^6*w*(physicalHeatSmoothedKernel (hθ i) (V i p) (x,y)).re) := by
      funext p
      simp only [F,hZ]
      ac_rfl
    have hG (p : Ω × (Fin (N i) → UnitTorusCandidate)) :=
      microscopicGaussianPairing_singleTensor_mul_weight φ W (ε i) (coupling strength (ε i)) ((R i)^6) w
        (fun _ ↦ unitTorusRealHeatBump (hθ i) x) (fun _ ↦ unitTorusRealHeatBump (hθ i) y) p.1
    have h := hi x y hxy
    change (μ i).real {p | z i/4 < |centeredKernelStatistic (μ i) (fun p ↦ w*F Z i x y p) p-
      w*microscopicGaussianPairing φ W (ε i) (coupling strength (ε i))
        (diagonalTensorTest (fun _ : Fin 1 ↦ (R i)^6) (fun _ ↦ unitTorusRealHeatBump (hθ i) x)
          (fun _ ↦ unitTorusRealHeatBump (hθ i) y)) p.1|} ≤
      (2+E)*Real.exp (-(1*L i*(z i)^2)) at h
    rw [hF] at h
    simp_rw [← hG] at h
    simpa only [pow_zero,mul_one] using h

set_option maxHeartbeats 3400000 in
set_option maxRecDepth 3500 in
theorem exists_eventually_physicalSmallThreshold_comparable_strict_with_margin
    {m δ α c A d a B H z₁ strength S : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1/4)
    (hα : 0 < α) (hα' : 2*α < 1) (hc : 0 < c) (hA : 0 < A) (hSize : A*c^2 ≤ 1/8)
    (hd : 0 < d) (ha : 1 < a) (ha' : Real.log a ≤ 1) (hB : 16 ≤ B) (hz₁ : 0 < z₁)
    (hstrength : 0 < strength) (hS : 0 ≤ S) {k₀ : ℕ} (hk₀ : 1 ≤ k₀) :
    ∃ c₁ > 0, ∀ {K rate tailRate : ℝ}, 1 ≤ K → 0 < rate → rate ≤ c₁ → 0 < tailRate →
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {I : Type*} {l : Filter I} (ε z u counterterm : I → ℝ)
      (hε : ∀ i, 0 < ε i) (hε₁ : ∀ i, ε i < 1)
      (hL : Tendsto (fun i ↦ logCutoff (ε i)) l atTop) (hz : Tendsto z l (𝓝[>] (0:ℝ)))
      (N : I → ℕ) (q : ∀ i, Fin (N i) → ScreeningRadius),
    let L (i : I) := logCutoff (ε i)
    let r₀ (i : I) := c*ε i
    let hr₀ (i : I) := mul_pos hc (hε i)
    let R (i : I) := r₀ i*Real.exp (u i)
    let hR (i : I) := mul_pos (hr₀ i) (Real.exp_pos (u i))
    let hθ (i : I) := mul_pos hα (sq_pos_of_pos (hR i))
    let ζ (i : I) := roughThreshold strength (L i) k₀
    let U (i : I) := clampedScreeningInitial hA.le strength (ε i) (counterterm i)
      (φ.sample W (ε i)) (φ.measurable_sample W (ε i))
    let μ (i : I) := physicalScreeningProductLaw P (L i) (q i)
    let V (i : I) := fun p ↦ effectivePotential (cutoffGreen m ((R i)^2) hm (pow_pos (hR i) 2))
      ((physicalScreeningOnProduct m hm (U i) (q i)).operator p)
    (∀ᶠ i in l, PhysicalOrdinaryReachedWindow P hm (hr₀ i) hα (L i) δ a B H (ε i*φ.radius)
      tailRate d 1 (K*ζ i) z₁ (u i) (U i) (q i)) →
    (∀ᶠ i in l, ε i*(2*(φ.radius+3)) < 1 ∧ |counterterm i| * (r₀ i)^2 ≤ 1/8 ∧
      |counterterm i| * (r₀ i)^2 ≤ S*coupling strength (ε i)^2 ∧ coupling strength (ε i) ≤ 1 ∧
      ζ i ≤ z i ∧ K*ζ i ≤ z₁ ∧ z i ≤ 1 ∧ physicalNonlinearPointSplitTime (u i) ≤ 0) →
    ∀ᶠ i in l, ∀ o : UnitTorus,
      (μ i).real (physicalRoughKernelGood (hθ i) (R i) (7*z i/8) (V i) o)ᶜ < Real.exp (-(rate*L i*(z i)^2)) := by
  obtain ⟨cap,hcap,hApply⟩ := exists_eventually_physicalSmallThreshold_comparable_strict_with_margin_uniform
    (H := H) hm hδ hδsmall hα hα' hc hA hSize hd ha ha' hB hz₁ hstrength hk₀
  exact ⟨cap,hcap,fun {K rate tailRate} ↦ hApply (K := K) (rate := rate) (tailRate := tailRate) hS⟩

set_option maxHeartbeats 2100000 in
theorem exists_eventually_physicalSmallThreshold_comparable_strict
    {m δ α c A d a B H z₁ strength S : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1/4)
    (hα : 0 < α) (hα' : 2*α < 1) (hc : 0 < c) (hA : 0 < A) (hSize : A*c^2 ≤ 1/8)
    (hd : 0 < d) (ha : 1 < a) (ha' : Real.log a ≤ 1) (hB : 16 ≤ B) (hz₁ : 0 < z₁)
    (hstrength : 0 < strength) (hS : 0 ≤ S) {k₀ : ℕ} (hk₀ : 1 ≤ k₀) :
    ∃ c₁ > 0, ∀ {K rate tailRate : ℝ}, 1 ≤ K → 0 < rate → rate ≤ c₁ → 0 < tailRate →
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {I : Type*} {l : Filter I} (ε z u counterterm : I → ℝ)
      (hε : ∀ i, 0 < ε i) (hε₁ : ∀ i, ε i < 1)
      (hL : Tendsto (fun i ↦ logCutoff (ε i)) l atTop) (hz : Tendsto z l (𝓝[>] (0:ℝ)))
      (N : I → ℕ) (q : ∀ i, Fin (N i) → ScreeningRadius),
    let L (i : I) := logCutoff (ε i)
    let r₀ (i : I) := c*ε i
    let hr₀ (i : I) := mul_pos hc (hε i)
    let R (i : I) := r₀ i*Real.exp (u i)
    let hR (i : I) := mul_pos (hr₀ i) (Real.exp_pos (u i))
    let hθ (i : I) := mul_pos hα (sq_pos_of_pos (hR i))
    let ζ (i : I) := roughThreshold strength (L i) k₀
    let U (i : I) := clampedScreeningInitial hA.le strength (ε i) (counterterm i)
      (φ.sample W (ε i)) (φ.measurable_sample W (ε i))
    let μ (i : I) := physicalScreeningProductLaw P (L i) (q i)
    let V (i : I) := fun p ↦ effectivePotential (cutoffGreen m ((R i)^2) hm (pow_pos (hR i) 2))
      ((physicalScreeningOnProduct m hm (U i) (q i)).operator p)
    (∀ᶠ i in l, PhysicalOrdinaryReachedWindow P hm (hr₀ i) hα (L i) δ a B H (ε i*φ.radius)
      tailRate d 1 (K*ζ i) z₁ (u i) (U i) (q i)) →
    (∀ᶠ i in l, ε i*(2*(φ.radius+3)) < 1 ∧ |counterterm i| * (r₀ i)^2 ≤ 1/8 ∧
      |counterterm i| * (r₀ i)^2 ≤ S*coupling strength (ε i)^2 ∧ coupling strength (ε i) ≤ 1 ∧
      ζ i ≤ z i ∧ K*ζ i ≤ z₁ ∧ z i ≤ 1 ∧ physicalNonlinearPointSplitTime (u i) ≤ 0) →
    ∀ᶠ i in l, ∀ o : UnitTorus,
      (μ i).real (physicalRoughKernelGood (hθ i) (R i) (z i) (V i) o)ᶜ < Real.exp (-(rate*L i*(z i)^2)) := by
  obtain ⟨c₁,hc₁,hMain⟩ := exists_eventually_physicalSmallThreshold_comparable_strict_with_margin (H := H)
    hm hδ hδsmall hα hα' hc hA hSize hd ha ha' hB hz₁ hstrength hS hk₀
  refine ⟨c₁,hc₁,?_⟩
  intro K rate tailRate hK hrate hrate' hTailRate Ω _ P _ φ W I l ε z u counterterm hε hε₁ hL hz N q
    L r₀ hr₀ R hR hθ ζ U μ V hWin hData
  have hMargin := hMain hK hrate hrate' hTailRate φ W ε z u counterterm hε hε₁ hL hz N q hWin hData
  filter_upwards [hMargin,hz self_mem_nhdsWithin] with i hi hz₀
  intro o
  have hz' : 0 < z i := hz₀
  exact (measureReal_physicalRoughKernelBad_antitone (μ i) (hθ i) (V i) o
    (show 7*z i/8 ≤ z i by linarith only [hz'])).trans_lt (hi o)

end FixedMass
