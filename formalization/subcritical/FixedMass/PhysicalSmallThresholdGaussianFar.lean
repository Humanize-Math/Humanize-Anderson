import FixedMass.PhysicalSmallThresholdGaussian
import FixedMass.PhysicalSmallThresholdWindowRates
import FixedMass.PhysicalSmallThresholdMidpointMean
import FixedMass.PhysicalSmallThresholdPointIdentities
import FixedMass.PhysicalInitialFarPoint
import FixedMass.PhysicalInitialFarPointBudget
import FixedMass.PhysicalNonlinearPointSplitRates
import FixedMass.PhysicalScalarPointWeightedTail
import FixedMass.PhysicalMeanPieceContinuity

/-! Strict small-threshold improvement when the linear contribution is
microscopic and the observation is beyond the midpoint cutoff. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass ENNReal Interval Topology

noncomputable section
namespace FixedMass

set_option maxHeartbeats 5600000 in
set_option maxRecDepth 3500 in
theorem exists_eventually_physicalSmallThreshold_gaussian_far_strict_with_margin_uniform
    {m δ α c A d a B H z₁ strength : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1/4)
    (hα : 0 < α) (hα' : 2*α < 1) (hc : 0 < c) (hA : 0 < A) (hSize : A*c^2 ≤ 1/8)
    (hd : 0 < d) (ha : 1 < a) (ha' : Real.log a ≤ Real.log (4/3))
    (hB : 16 ≤ B) (hH : 0 ≤ H) (hz₁ : 0 < z₁) (hstrength : 0 < strength)
    {k₀ : ℕ} (hk₀ : 1 ≤ k₀) :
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
    let r (i : I) (v : ℝ) := r₀ i*Real.exp v
    let R (i : I) := r i (u i)
    let hR (i : I) := mul_pos (hr₀ i) (Real.exp_pos (u i))
    let hθ (i : I) := mul_pos hα (sq_pos_of_pos (hR i))
    let ζ (i : I) := roughThreshold strength (L i) k₀
    let U (i : I) := clampedScreeningInitial hA.le strength (ε i) (counterterm i)
      (φ.sample W (ε i)) (φ.measurable_sample W (ε i))
    let μ (i : I) := physicalScreeningProductLaw P (L i) (q i)
    let V (i : I) := fun p ↦ effectivePotential (cutoffGreen m ((R i)^2) hm (pow_pos (hR i) 2))
      ((physicalScreeningOnProduct m hm (U i) (q i)).operator p)
    let t (j : ℕ) := (j:ℝ)*Real.log a
    let mid (i : I) := max 0 (physicalNonlinearPointSplitTime (u i))
    let j (i : I) := screeningClockPrefixIndex t (N i) (mid i)
    let hj (i : I) := screeningClockPrefixIndex_le t (N i) (mid i)
    let qₘ (i : I) := q i ∘ Fin.castLE (hj i)
    let μₘ (i : I) := physicalScreeningProductLaw P (L i) (qₘ i)
    let Vₘ (i : I) := ordinaryEffectivePath hm (r₀ i) (physicalScreeningValidOnProduct hm (U i) (qₘ i)).operator (mid i)
    (∀ᶠ i in l, PhysicalOrdinaryReachedWindow P hm (hr₀ i) hα (L i) δ a B H (ε i*φ.radius)
      tailRate d 1 (K*ζ i) z₁ (u i) (U i) (q i)) →
    (∀ᶠ i in l, PhysicalOrdinaryPastRough P hm (hr₀ i) hα (L i) a tailRate 1 (ζ i) z₁ (U i) (q i)) →
    (∀ᶠ i in l, ε i*(2*(φ.radius+3)) < 1 ∧ |counterterm i| * (r₀ i)^2 ≤ 1/8 ∧
      |counterterm i| * (r₀ i)^2 ≤ S*coupling strength (ε i)^2 ∧
      ζ i ≤ z i ∧ K*ζ i ≤ z₁ ∧ z i ≤ 1 ∧ 0 ≤ physicalNonlinearPointSplitTime (u i) ∧ u i-20*Real.log (L i) ≤ 0) →
    ∀ {Aband Dy : ℝ} (hAband : 0 ≤ Aband) (hDy : 0 ≤ Dy) (j₀ : ℕ),
    (∀ᶠ i in l, |physicalNormalizedMean P (L i) m hm (r₀ i) hA.le strength (ε i)
      (φ.sample W (ε i)) (φ.measurable_sample W (ε i)) (qₘ i)
      (unitTorusConstantDomain : UnitTorusL2) (counterterm i,mid i)| ≤ Aband*(coupling strength (ε i))^2) →
    (∀ᶠ i in l, ordinaryCumulantNorm 1 (r i (mid i)) (removeCumulantDiagonal (α*cutoffTime (r₀ i) (mid i))
      (physicalRelativeCumulant (μₘ i) (mul_pos hα (cutoffTime_pos (hr₀ i) (mid i))) (fun _ : Fin 1 ↦ Vₘ i)
        physicalMeanEndpointOrder)) ≤ Dy*(1+Real.log (L i))^j₀*(coupling strength (ε i))^2) →
    ∀ᶠ i in l, ∀ o : UnitTorus,
      (μ i).real (physicalRoughKernelGood (hθ i) (R i) (7*z i/8) (V i) o)ᶜ < Real.exp (-(rate*L i*(z i)^2)) := by
  obtain ⟨Bnear,hBnear,c₁,hc₁,hStrict⟩ := exists_eventually_physicalSmallThreshold_gaussian_strict_uniform_with_margin
    hm hδ hα hstrength (b := 1) zero_lt_one hk₀
  refine ⟨c₁,hc₁,?_⟩
  intro S K rate tailRate hS hK hrate hrate' hTailRate Ω _ P _ φ W I l ε z u counterterm hε hε₁ hL hz N q
    L r₀ hr₀ r R hR hθ ζ U μ V t mid j hj qₘ μₘ Vₘ hWin hPast hData Aband Dy hAband hDy j₀ hMean hCumulant
  let start (i : I) := max 0 (u i-20*Real.log (L i))
  let ℓ (i : I) := screeningClockPrefixIndex t (N i) (start i)
  let hℓ (i : I) := screeningClockPrefixIndex_le t (N i) (start i)
  let X (i : I) := ordinaryEffectivePath hm (r₀ i)
    (physicalScreeningOnSchedulePrefix m hm (U i) (q i) (Nat.zero_le (N i))).operator 0
  let X' (i : I) := ordinaryEffectivePath hm (r₀ i)
    (physicalScreeningOnSchedulePrefix m hm (U i) (q i) (hℓ i)).operator (start i)
  let Y (i : I) := ordinaryEffectivePath hm (r₀ i)
    (physicalScreeningOnSchedulePrefix m hm (U i) (q i) (hj i)).operator (mid i)
  let Z (i : I) := ordinaryEffectivePath hm (r₀ i) (physicalScreeningOnProduct m hm (U i) (q i)).operator (u i)
  have hZ (i : I) : Z i = V i := ordinaryEffectivePath_eq_atRadius hm (hr₀ i) (hR i) _ _ (mul_comm _ _)
  let F (A₁ : ∀ i, Ω × (Fin (N i) → UnitTorusCandidate) → UnitTorusOperator)
      (i : I) (x y : UnitTorus) (p : Ω × (Fin (N i) → UnitTorusCandidate)) :=
    (R i)^6*(physicalHeatSmoothedKernel (hθ i) (A₁ i p) (x,y)).re
  have hBnear' : 0 ≤ Bnear+2 := by positivity
  have hScale : ∀ᶠ i in l, 0 < z i ∧ z i ≤ 1 ∧ ζ i ≤ z i ∧ K*ζ i ≤ z₁ ∧
      0 ≤ physicalNonlinearPointSplitTime (u i) := by
    filter_upwards [hData,hz self_mem_nhdsWithin] with i h hz₀
    exact ⟨hz₀,h.2.2.2.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.2.1⟩
  obtain ⟨C,D,Dlate,Mmean,hC,hD,hDlate,hMmean,hRates⟩ := exists_eventually_physicalSmallThreshold_window_rates_weak_cutoff
    hm hδ hα hα' hc hA.le hd ha ha' hB hH hTailRate hz₁ hstrength (J := 1) zero_lt_one hK hk₀ φ W
  have hRates' := hRates ε z u counterterm hε hL N q hWin hPast hScale
  have hClocks : ∀ᶠ i in l, X' i = X i ∧ mid i = physicalNonlinearPointSplitTime (u i) ∧
      (L i)^(-(20:ℝ)) ≤ r₀ i/R i ∧ r₀ i ≤ R i ∧ α*(r₀ i)^2 ≤ α*(R i)^2/2 := by
    filter_upwards [hWin,hData,hScale,hL.eventually_ge_atTop (2:ℝ)] with i hW hD' hS hLi
    obtain ⟨hS₀,hℓ₀,hMid,hLow,hR₀,hTime⟩ := physicalSmallThreshold_microscopic_far_clock ha hLi (hr₀ i) hα.le
      hW.clock_lower hW.clock_upper hS.2.2.2.2 hD'.2.2.2.2.2.2.2
    have hStartEq : start i=0 := hS₀
    have hIndexEq : ℓ i=0 := hℓ₀
    have hX : X' i = X i := ordinaryEffectivePath_prefix_eq_of_index_time (r₀ := r₀ i)
      hm (U i) (q i) (hℓ i) (Nat.zero_le (N i)) hIndexEq hStartEq
    exact ⟨hX,hMid,hLow,hR₀,hTime⟩
  have hInit : ∀ᶠ i in l, ∀ᵐ ω ∂P, physicalScreeningGapAt m hm (hr₀ i) δ ((U i).operator ω) := by
    filter_upwards [hData] with i h
    apply ae_of_all
    intro ω
    have hG := physicalScreeningGapAt_of_initial_clamp (δ := δ) (strength := strength)
      hm hA.le (hε i) hc hδsmall hSize h.2.1 (φ.sample W (ε i) ω)
    change physicalScreeningGapAt m hm (hr₀ i) δ ((U i).operator ω)
    rw [clampedScreeningInitial_operator_eq hA.le strength (ε i) (counterterm i)
      (φ.sample W (ε i)) (φ.measurable_sample W (ε i)) ω]
    exact physicalScreeningGapAt_between hm (hr₀ i) (hr₀ i) hδ le_rfl
      (le_mul_of_one_le_left (sq_nonneg _) (by linarith only [hδ])) _ hG
  have hGapRaw : ∀ᶠ i in l, ∀ᵐ p ∂(μ i), physicalScreeningGapAt m hm (hR i) δ
      ((physicalScreeningOnProduct m hm (U i) (q i)).operator p) := by
    filter_upwards [hWin] with i hW
    refine physicalScreeningGapAt_raw_ae_of_valid (P := P) (L i) m hm (q i) (U i) (hR i) ?_
    have hQ : q i ∘ Fin.castLE (le_refl (N i)) = q i := funext fun p ↦ congrArg (q i) (Fin.ext rfl)
    have h := hW.gap (N i) le_rfl (u i) ⟨hW.clock_lower,(le_refl _).trans_eq (if_pos rfl).symm⟩
    rwa [hQ] at h
  have hMean' := eventually_physicalSmallThreshold_midpoint_mean φ W hm hδ hα hc hA.le ha hstrength hAband hDy
    hMmean hBnear' hk₀ ε z u counterterm hε hL hz N q hWin
    (hScale.mono fun _ h ↦ ⟨h.2.2.1,h.2.2.2.2⟩) hMean hCumulant
    (hRates'.mono fun _ h x y ↦ (h.2.2.2 x y).2.2)
  let η (i : I) := r i (mid i)/R i
  let e (i : I) := j i-ℓ i
  let M := 1+|Real.log (1:ℝ)|+20+|Real.log strength|+1/2
  let J₁ := 2+(|Real.log (1:ℝ)|+20)/Real.log a
  let D₀ := 2+|Real.log (1/2)|/Real.log a
  let n₀ := ⌈D₀⌉₊
  let J₂ : ℝ := (n₀:ℝ)+1
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hJ₁ : 0 ≤ J₁ := by
    have h := div_nonneg (add_nonneg (abs_nonneg (Real.log 1)) (by norm_num : (0:ℝ)≤20)) (Real.log_pos ha).le
    dsimp only [J₁]
    positivity
  have hJ₂ : 0 ≤ J₂ := by dsimp only [J₂]; positivity
  obtain ⟨Cinit,Min,hCinit,hMin,hRaw⟩ := eventually_measure_physicalInitialFarPoint_remainder_le
    hm hδ hδsmall hα hc hA (J := 1) zero_lt_one hstrength hS φ W
  let q₀ (i : I) := r₀ i/R i
  let init (i : I) := Cinit*((1+|Real.log (q₀ i)|+|Real.log (z i)|)^4*
    (z i/Real.sqrt (L i)+(z i)^2*(q₀ i)^2)+(z i)^2*(q₀ i)^3)
  let early (i : I) := 2*C*((((e i:ℕ):ℝ)+1)*(M*(1+Real.log (L i)))^4*(z i/Real.sqrt (L i))*
    (1+Real.log (L i))^(2*k₀)+(D+48*Real.exp 1)*(z i)^2*(η i)^2*(1+|Real.log (η i)|+|Real.log (z i)|)^4)
  let late (i : I) := J₂*Dlate*(z i)^2
  let E (i : I) := Real.exp (-(L i*(z i)^2))
  let pInit (i : I) := Min*E i
  let pEarly (i : I) := ((e i:ℝ)+1)*(8*E i)
  let pLate (i : I) := J₂*(2*E i)
  let Xc (i : I) (x y : UnitTorus) := centeredKernelStatistic (μ i) (F X i x y)
  let Yc (i : I) (x y : UnitTorus) := centeredKernelStatistic (μ i) (F Y i x y)
  let Zc (i : I) (x y : UnitTorus) := centeredKernelStatistic (μ i) (F V i x y)
  let G (i : I) (x y : UnitTorus) (p : Ω × (Fin (N i) → UnitTorusCandidate)) :=
    microscopicGaussianPairing φ W (ε i) (coupling strength (ε i))
      (diagonalTensorTest (fun _ : Fin 1 ↦ (R i)^6) (fun _ ↦ unitTorusRealHeatBump (hθ i) x)
        (fun _ ↦ unitTorusRealHeatBump (hθ i) y)) p.1
  obtain ⟨B₀,hB₀,hMicroscopic⟩ := exists_physicalInitialFarPoint_error_budget hCinit hstrength
  obtain ⟨B₁,hB₁,hBudget⟩ := exists_physicalNonlinearPointSplit_literal_error_budget
    hC hDlate.le hM (J := D+48*Real.exp 1) (by positivity) hJ₁ hJ₂
  have hErr : ∀ᶠ i in l, (init i+early i)+late i ≤
      (B₀+B₁)*z i*((1+Real.log (L i))^(2*k₀+5)/Real.sqrt (L i)+z i*(1+|Real.log (z i)|)^4) := by
    filter_upwards [hL.eventually_ge_atTop (1:ℝ),hRates',hScale,hClocks] with i hLi ht hS hK
    have hq : 0 < q₀ i := div_pos (hr₀ i) (hR i)
    have hA' := hMicroscopic hLi hS.1 hS.2.1 hq
      ((div_le_one (hR i)).2 hK.2.2.2.1) hK.2.2.1 hk₀ hS.2.2.1
    have hB' := hBudget (k₀ := k₀) (e := e i) (n := n₀) hLi hS.1 ht.1 ht.2.1 ht.2.2.1 (le_refl J₂)
    rw [add_assoc]
    exact (add_le_add hA' hB').trans_eq (by rw [add_mul B₀ B₁,add_mul (B₀*z i) (B₁*z i)])
  have hInitTail : ∀ᶠ i in l, ∀ x y, (μ i).real {p | init i < |Xc i x y p-G i x y p|} ≤ pInit i := by
    filter_upwards [hL.eventually hRaw,hWin,hData,hScale,hClocks,hInit] with i h hW hD' hS hK hG
    intro x y
    letI : Fact (0 < (1:ℝ)/R i) := ⟨one_div_pos.mpr (hR i)⟩
    have hPer := (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (show α ≤ 4*α by linarith only [hα]))
      (by norm_num : (0:ℝ)≤2)).trans hW.heat_periodic
    have hrUpper := hK.2.2.2.1
    have hrPi := (mul_le_mul_of_nonneg_left hrUpper (by positivity : 0 ≤ 2*Real.pi)).trans hW.radius_periodic
    have hrTime := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hr₀ i).le hrUpper 2) hα.le) (by norm_num : (0:ℝ)≤4)).trans hW.heat_time_small
    have h := h (hε i) (hR i) (hε₁ i) rfl hD'.1 hSize hD'.2.1
      ((mul_comm _ _).le.trans hD'.2.2.1) hrUpper (hrUpper.trans hW.radius_le_half) hrPi hrTime hPer
      hK.2.2.2.2 hS.1 hS.2.1 hK.2.2.1 hk₀ hS.2.2.1 (q i) hG x y
    simpa only [one_mul,init,q₀,Xc,G,pInit,E,F] using h
  have hEarlyTail : ∀ᶠ i in l, ∀ x y, (μ i).real {p | early i < |Yc i x y p-Xc i x y p|} ≤ pEarly i := by
    filter_upwards [hRates',hClocks] with i ht hK
    intro x y
    have h : (μ i).real {p | early i < |Yc i x y p-centeredKernelStatistic (μ i) (F X' i x y) p|} ≤ pEarly i := by
      simpa only [one_mul,early,Yc,pEarly,E] using (ht.2.2.2 x y).1
    have hFX : F X' i x y = F X i x y := congrArg
      (fun A p ↦ (R i)^6*(physicalHeatSmoothedKernel (hθ i) (A p) (x,y)).re) hK.1
    rw [hFX] at h
    exact h
  have hLateTail : ∀ᶠ i in l, ∀ x y, (μ i).real {p | late i < |Zc i x y p-Yc i x y p|} ≤ pLate i := by
    filter_upwards [hRates'] with i ht
    intro x y
    have h : (μ i).real {p | Dlate*(z i)^2 <
        |centeredKernelStatistic (μ i) (F Z i x y) p-Yc i x y p|} ≤ D₀*(2*E i) := by
      simpa only [one_mul,Yc,E] using (ht.2.2.2 x y).2.1
    have hFZ : F Z i x y = F V i x y := congrArg
      (fun A p ↦ (R i)^6*(physicalHeatSmoothedKernel (hθ i) (A p) (x,y)).re) (hZ i)
    rw [hFZ] at h
    exact measureReal_centered_sub_tail_nat_ge hDlate.le (by positivity) h
  letI (i : I) : IsFiniteMeasure (μ i) := by
    letI : IsProbabilityMeasure (μ i) := physicalScreeningProductLaw_isProbabilityMeasure P (L i) (q i)
    infer_instance
  have hEarlySum : ∀ᶠ i in l, ∀ x y,
      (μ i).real {p | init i+early i < |Yc i x y p-G i x y p|} ≤ pInit i+pEarly i := by
    filter_upwards [hInitTail,hEarlyTail] with i hi he
    exact fun x y ↦ measureReal_abs_sub_gt_le_of_split (μ i) (G i x y) (Xc i x y) (Yc i x y)
      (init i) (early i) (pInit i) (pEarly i) (hi x y) (he x y)
  have hTail := eventually_measure_weighted_scalar_remainder_le_of_split μ L z R hL hz hR hBnear'
    (add_nonneg hB₀ hB₁) hstrength hk₀ (hScale.mono fun _ h ↦ h.2.2.1) (2*k₀+5) 4
    (fun i ↦ init i+early i) late (fun i ↦ pInit i+pEarly i) pLate hErr G Yc Zc hEarlySum hLateTail
  have hCount : ∀ᶠ i in l, (pInit i+pEarly i)+pLate i ≤ (Min+8*J₁+2*J₂)*L i*E i := by
    filter_upwards [hRates',hL.eventually_ge_atTop (1:ℝ)] with i hi hLi
    have hLog : 1+Real.log (L i) ≤ L i := by
      have h := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hLi)
      linarith only [h]
    have hFirst : ((e i:ℝ)+1) ≤ J₁*L i := hi.2.2.1.trans (mul_le_mul_of_nonneg_left hLog hJ₁)
    have hSecond : J₂ ≤ J₂*L i := le_mul_of_one_le_right hJ₂ hLi
    have hThird : Min ≤ Min*L i := le_mul_of_one_le_right hMin.le hLi
    calc
      _ ≤ ((Min*L i)*E i+(J₁*L i)*(8*E i))+(J₂*L i)*(2*E i) :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_right hThird (by positivity))
          (mul_le_mul_of_nonneg_right hFirst (by positivity))) (mul_le_mul_of_nonneg_right hSecond (by positivity))
      _ = _ := by ring
  have hSc : ∀ᶠ i in l, R i ≤ 1 ∧ 2*Real.pi*R i ≤ 1 ∧ 4*(α*(R i)^2) ≤ 1 ∧
      2*Real.sqrt (2*α) ≤ 1/R i ∧ 0 < ε i ∧ ε i < 1 ∧ 0 < z i ∧ ζ i ≤ z i ∧ z i ≤ 1 := by
    filter_upwards [hWin,hScale] with i hW hS
    have hPer' := (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (show 2*α≤4*α by linarith only [hα]))
      (by norm_num : (0:ℝ)≤2)).trans hW.heat_periodic
    exact ⟨hW.radius_le_half.trans (by norm_num),hW.radius_periodic,hW.heat_time_small,hPer',hε i,hε₁ i,hS.1,hS.2.2.1,hS.2.1⟩
  refine hStrict φ W ε R (fun _ ↦ A) counterterm z hL hR (fun _ ↦ hA.le) hSc N q
    (K := Min+8*J₁+2*J₂) (by positivity) 1 hrate hrate' hGapRaw ?_ ?_
  · filter_upwards [hMean'] with i hi
    intro x y hxy
    have h := hi x y hxy
    change |∫ p, (R i)^6*(1+dist x y/R i)^16*(physicalHeatSmoothedKernel (hθ i) (Z i p) (x,y)).re ∂(μ i)|
      ≤ z i/4 at h
    rw [hZ i] at h
    exact h
  · filter_upwards [hTail,hCount] with i hi hSum
    intro x y hxy
    let w := (1+dist x y/R i)^16
    have hF : (fun p ↦ w*F V i x y p) = (fun p ↦
        (R i)^6*w*(physicalHeatSmoothedKernel (hθ i) (V i p) (x,y)).re) := by
      funext p
      dsimp only [F]
      ac_rfl
    have hG (p : Ω × (Fin (N i) → UnitTorusCandidate)) :=
      microscopicGaussianPairing_singleTensor_mul_weight φ W (ε i) (coupling strength (ε i)) ((R i)^6) w
        (fun _ ↦ unitTorusRealHeatBump (hθ i) x) (fun _ ↦ unitTorusRealHeatBump (hθ i) y) p.1
    have h := (hi x y hxy).trans hSum
    change (μ i).real {p | z i/4 < |w*centeredKernelStatistic (μ i) (F V i x y) p-
      w*microscopicGaussianPairing φ W (ε i) (coupling strength (ε i))
        (diagonalTensorTest (fun _ : Fin 1 ↦ (R i)^6) (fun _ ↦ unitTorusRealHeatBump (hθ i) x)
          (fun _ ↦ unitTorusRealHeatBump (hθ i) y)) p.1|} ≤ _ at h
    simp_rw [← centeredKernelStatistic_mul_const,← hG] at h
    rw [hF] at h
    simpa only [pow_one,one_mul,E] using h

set_option maxHeartbeats 3400000 in
set_option maxRecDepth 3500 in
theorem exists_eventually_physicalSmallThreshold_gaussian_far_strict_with_margin
    {m δ α c A d a B H z₁ strength S : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1/4)
    (hα : 0 < α) (hα' : 2*α < 1) (hc : 0 < c) (hA : 0 < A) (hSize : A*c^2 ≤ 1/8)
    (hd : 0 < d) (ha : 1 < a) (ha' : Real.log a ≤ Real.log (4/3))
    (hB : 16 ≤ B) (hH : 0 ≤ H) (hz₁ : 0 < z₁) (hstrength : 0 < strength) (hS : 0 ≤ S)
    {k₀ : ℕ} (hk₀ : 1 ≤ k₀) :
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
    let r (i : I) (v : ℝ) := r₀ i*Real.exp v
    let R (i : I) := r i (u i)
    let hR (i : I) := mul_pos (hr₀ i) (Real.exp_pos (u i))
    let hθ (i : I) := mul_pos hα (sq_pos_of_pos (hR i))
    let ζ (i : I) := roughThreshold strength (L i) k₀
    let U (i : I) := clampedScreeningInitial hA.le strength (ε i) (counterterm i)
      (φ.sample W (ε i)) (φ.measurable_sample W (ε i))
    let μ (i : I) := physicalScreeningProductLaw P (L i) (q i)
    let V (i : I) := fun p ↦ effectivePotential (cutoffGreen m ((R i)^2) hm (pow_pos (hR i) 2))
      ((physicalScreeningOnProduct m hm (U i) (q i)).operator p)
    let t (j : ℕ) := (j:ℝ)*Real.log a
    let mid (i : I) := max 0 (physicalNonlinearPointSplitTime (u i))
    let j (i : I) := screeningClockPrefixIndex t (N i) (mid i)
    let hj (i : I) := screeningClockPrefixIndex_le t (N i) (mid i)
    let qₘ (i : I) := q i ∘ Fin.castLE (hj i)
    let μₘ (i : I) := physicalScreeningProductLaw P (L i) (qₘ i)
    let Vₘ (i : I) := ordinaryEffectivePath hm (r₀ i) (physicalScreeningValidOnProduct hm (U i) (qₘ i)).operator (mid i)
    (∀ᶠ i in l, PhysicalOrdinaryReachedWindow P hm (hr₀ i) hα (L i) δ a B H (ε i*φ.radius)
      tailRate d 1 (K*ζ i) z₁ (u i) (U i) (q i)) →
    (∀ᶠ i in l, PhysicalOrdinaryPastRough P hm (hr₀ i) hα (L i) a tailRate 1 (ζ i) z₁ (U i) (q i)) →
    (∀ᶠ i in l, ε i*(2*(φ.radius+3)) < 1 ∧ |counterterm i| * (r₀ i)^2 ≤ 1/8 ∧
      |counterterm i| * (r₀ i)^2 ≤ S*coupling strength (ε i)^2 ∧
      ζ i ≤ z i ∧ K*ζ i ≤ z₁ ∧ z i ≤ 1 ∧ 0 ≤ physicalNonlinearPointSplitTime (u i) ∧ u i-20*Real.log (L i) ≤ 0) →
    ∀ {Aband Dy : ℝ} (hAband : 0 ≤ Aband) (hDy : 0 ≤ Dy) (j₀ : ℕ),
    (∀ᶠ i in l, |physicalNormalizedMean P (L i) m hm (r₀ i) hA.le strength (ε i)
      (φ.sample W (ε i)) (φ.measurable_sample W (ε i)) (qₘ i)
      (unitTorusConstantDomain : UnitTorusL2) (counterterm i,mid i)| ≤ Aband*(coupling strength (ε i))^2) →
    (∀ᶠ i in l, ordinaryCumulantNorm 1 (r i (mid i)) (removeCumulantDiagonal (α*cutoffTime (r₀ i) (mid i))
      (physicalRelativeCumulant (μₘ i) (mul_pos hα (cutoffTime_pos (hr₀ i) (mid i))) (fun _ : Fin 1 ↦ Vₘ i)
        physicalMeanEndpointOrder)) ≤ Dy*(1+Real.log (L i))^j₀*(coupling strength (ε i))^2) →
    ∀ᶠ i in l, ∀ o : UnitTorus,
      (μ i).real (physicalRoughKernelGood (hθ i) (R i) (7*z i/8) (V i) o)ᶜ < Real.exp (-(rate*L i*(z i)^2)) := by
  obtain ⟨cap,hcap,hApply⟩ := exists_eventually_physicalSmallThreshold_gaussian_far_strict_with_margin_uniform
    hm hδ hδsmall hα hα' hc hA hSize hd ha ha' hB hH hz₁ hstrength hk₀
  exact ⟨cap,hcap,fun {K rate tailRate} ↦ hApply (K := K) (rate := rate) (tailRate := tailRate) hS⟩

set_option maxHeartbeats 2100000 in
theorem exists_eventually_physicalSmallThreshold_gaussian_far_strict
    {m δ α c A d a B H z₁ strength S : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1/4)
    (hα : 0 < α) (hα' : 2*α < 1) (hc : 0 < c) (hA : 0 < A) (hSize : A*c^2 ≤ 1/8)
    (hd : 0 < d) (ha : 1 < a) (ha' : Real.log a ≤ Real.log (4/3))
    (hB : 16 ≤ B) (hH : 0 ≤ H) (hz₁ : 0 < z₁) (hstrength : 0 < strength) (hS : 0 ≤ S)
    {k₀ : ℕ} (hk₀ : 1 ≤ k₀) :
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
    let r (i : I) (v : ℝ) := r₀ i*Real.exp v
    let R (i : I) := r i (u i)
    let hR (i : I) := mul_pos (hr₀ i) (Real.exp_pos (u i))
    let hθ (i : I) := mul_pos hα (sq_pos_of_pos (hR i))
    let ζ (i : I) := roughThreshold strength (L i) k₀
    let U (i : I) := clampedScreeningInitial hA.le strength (ε i) (counterterm i)
      (φ.sample W (ε i)) (φ.measurable_sample W (ε i))
    let μ (i : I) := physicalScreeningProductLaw P (L i) (q i)
    let V (i : I) := fun p ↦ effectivePotential (cutoffGreen m ((R i)^2) hm (pow_pos (hR i) 2))
      ((physicalScreeningOnProduct m hm (U i) (q i)).operator p)
    let t (j : ℕ) := (j:ℝ)*Real.log a
    let mid (i : I) := max 0 (physicalNonlinearPointSplitTime (u i))
    let j (i : I) := screeningClockPrefixIndex t (N i) (mid i)
    let hj (i : I) := screeningClockPrefixIndex_le t (N i) (mid i)
    let qₘ (i : I) := q i ∘ Fin.castLE (hj i)
    let μₘ (i : I) := physicalScreeningProductLaw P (L i) (qₘ i)
    let Vₘ (i : I) := ordinaryEffectivePath hm (r₀ i) (physicalScreeningValidOnProduct hm (U i) (qₘ i)).operator (mid i)
    (∀ᶠ i in l, PhysicalOrdinaryReachedWindow P hm (hr₀ i) hα (L i) δ a B H (ε i*φ.radius)
      tailRate d 1 (K*ζ i) z₁ (u i) (U i) (q i)) →
    (∀ᶠ i in l, PhysicalOrdinaryPastRough P hm (hr₀ i) hα (L i) a tailRate 1 (ζ i) z₁ (U i) (q i)) →
    (∀ᶠ i in l, ε i*(2*(φ.radius+3)) < 1 ∧ |counterterm i| * (r₀ i)^2 ≤ 1/8 ∧
      |counterterm i| * (r₀ i)^2 ≤ S*coupling strength (ε i)^2 ∧
      ζ i ≤ z i ∧ K*ζ i ≤ z₁ ∧ z i ≤ 1 ∧ 0 ≤ physicalNonlinearPointSplitTime (u i) ∧ u i-20*Real.log (L i) ≤ 0) →
    ∀ {Aband Dy : ℝ} (hAband : 0 ≤ Aband) (hDy : 0 ≤ Dy) (j₀ : ℕ),
    (∀ᶠ i in l, |physicalNormalizedMean P (L i) m hm (r₀ i) hA.le strength (ε i)
      (φ.sample W (ε i)) (φ.measurable_sample W (ε i)) (qₘ i)
      (unitTorusConstantDomain : UnitTorusL2) (counterterm i,mid i)| ≤ Aband*(coupling strength (ε i))^2) →
    (∀ᶠ i in l, ordinaryCumulantNorm 1 (r i (mid i)) (removeCumulantDiagonal (α*cutoffTime (r₀ i) (mid i))
      (physicalRelativeCumulant (μₘ i) (mul_pos hα (cutoffTime_pos (hr₀ i) (mid i))) (fun _ : Fin 1 ↦ Vₘ i)
        physicalMeanEndpointOrder)) ≤ Dy*(1+Real.log (L i))^j₀*(coupling strength (ε i))^2) →
    ∀ᶠ i in l, ∀ o : UnitTorus,
      (μ i).real (physicalRoughKernelGood (hθ i) (R i) (z i) (V i) o)ᶜ < Real.exp (-(rate*L i*(z i)^2)) := by
  obtain ⟨c₁,hc₁,hMain⟩ := exists_eventually_physicalSmallThreshold_gaussian_far_strict_with_margin
    hm hδ hδsmall hα hα' hc hA hSize hd ha ha' hB hH hz₁ hstrength hS hk₀
  refine ⟨c₁,hc₁,?_⟩
  intro K rate tailRate hK hrate hrate' hTailRate Ω _ P _ φ W I l ε z u counterterm hε hε₁ hL hz N q
    L r₀ hr₀ r R hR hθ ζ U μ V t mid j hj qₘ μₘ Vₘ hWin hPast hData Aband Dy hAband hDy j₀ hMean hCumulant
  have hMargin := hMain hK hrate hrate' hTailRate φ W ε z u counterterm hε hε₁ hL hz N q
    hWin hPast hData hAband hDy j₀ hMean hCumulant
  filter_upwards [hMargin,hz self_mem_nhdsWithin] with i hi hz₀
  intro o
  have hz' : 0 < z i := hz₀
  exact (measureReal_physicalRoughKernelBad_antitone (μ i) (hθ i) (V i) o
    (show 7*z i/8 ≤ z i by linarith only [hz'])).trans_lt (hi o)

end FixedMass
