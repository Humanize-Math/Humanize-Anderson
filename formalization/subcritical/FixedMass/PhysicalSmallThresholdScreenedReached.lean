import FixedMass.PhysicalSmallThresholdScreenedAuxiliary
import FixedMass.PhysicalSmallThresholdWindowRates
import FixedMass.PhysicalSmallThresholdMidpointMean
import FixedMass.PhysicalScreenedLinearReachedData
import FixedMass.PhysicalSmallThresholdPointIdentities
import FixedMass.PhysicalNonlinearPointSplitRates
import FixedMass.PhysicalScalarPointWeightedTail

/-! Strict small-threshold improvement when the linear contribution is
read from a nonmicroscopic reached screening prefix. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass ENNReal Interval Topology

noncomputable section
namespace FixedMass

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 3500 in
theorem exists_eventually_physicalSmallThreshold_screened_reached_strict_with_margin
    {m δ α c A d a B H z₁ strength C₀ : ℝ} (hm : 0 < m) (hδ : 0 < δ)
    (hα : 0 < α) (hα' : 2*α < 1) (hc : 0 < c) (hA : 0 ≤ A)
    (hd : 0 < d) (ha : 1 < a) (ha' : Real.log a ≤ Real.log (4/3))
    (hB : 16 ≤ B) (hH : 0 ≤ H) (hz₁ : 0 < z₁) (hstrength : 0 < strength) (hC₀ : 0 ≤ C₀)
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
    let U (i : I) := clampedScreeningInitial hA strength (ε i) (counterterm i)
      (φ.sample W (ε i)) (φ.measurable_sample W (ε i))
    let μ (i : I) := physicalScreeningProductLaw P (L i) (q i)
    let V (i : I) := fun p ↦ effectivePotential (cutoffGreen m ((R i)^2) hm (pow_pos (hR i) 2))
      ((physicalScreeningOnProduct m hm (U i) (q i)).operator p)
    let t (j : ℕ) := (j:ℝ)*Real.log a
    let start (i : I) := max 0 (u i-20*Real.log (L i))
    let mid (i : I) := max 0 (physicalNonlinearPointSplitTime (u i))
    let ℓ (i : I) := screeningClockPrefixIndex t (N i) (start i)
    let j (i : I) := screeningClockPrefixIndex t (N i) (mid i)
    let hℓ (i : I) := screeningClockPrefixIndex_le t (N i) (start i)
    let hj (i : I) := screeningClockPrefixIndex_le t (N i) (mid i)
    let qₛ (i : I) := q i ∘ Fin.castLE (hℓ i)
    let qₘ (i : I) := q i ∘ Fin.castLE (hj i)
    let μₛ (i : I) := physicalScreeningProductLaw P (L i) (qₛ i)
    let μₘ (i : I) := physicalScreeningProductLaw P (L i) (qₘ i)
    let Xₛ (i : I) := ordinaryEffectivePath hm (r₀ i) (physicalScreeningOnProduct m hm (U i) (qₛ i)).operator (start i)
    let Vₘ (i : I) := ordinaryEffectivePath hm (r₀ i) (physicalScreeningValidOnProduct hm (U i) (qₘ i)).operator (mid i)
    (∀ᶠ i in l, PhysicalOrdinaryReachedWindow P hm (hr₀ i) hα (L i) δ a B H (ε i*φ.radius)
      tailRate d 1 (K*ζ i) z₁ (u i) (U i) (q i)) →
    (∀ᶠ i in l, PhysicalOrdinaryPastRough P hm (hr₀ i) hα (L i) a tailRate 1 (ζ i) z₁ (U i) (q i)) →
    (∀ᶠ i in l, ζ i ≤ z i ∧ K*ζ i ≤ z₁ ∧ z i ≤ 1 ∧ 0 ≤ u i-20*Real.log (L i)) →
    (∀ᶠ i in l, ‖(L i:ℂ)*physicalArityFullMass (μₛ i)
      (mul_pos hα (sq_pos_of_pos (mul_pos (hr₀ i) (Real.exp_pos (start i))))) (Xₛ i) 2‖ ≤ C₀) →
    ∀ {Aband Dy : ℝ} (hAband : 0 ≤ Aband) (hDy : 0 ≤ Dy) (j₀ : ℕ),
    (∀ᶠ i in l, |physicalNormalizedMean P (L i) m hm (r₀ i) hA strength (ε i)
      (φ.sample W (ε i)) (φ.measurable_sample W (ε i)) (qₘ i)
      (unitTorusConstantDomain : UnitTorusL2) (counterterm i,mid i)| ≤ Aband*(coupling strength (ε i))^2) →
    (∀ᶠ i in l, ordinaryCumulantNorm 1 (r i (mid i)) (removeCumulantDiagonal (α*cutoffTime (r₀ i) (mid i))
      (physicalRelativeCumulant (μₘ i) (mul_pos hα (cutoffTime_pos (hr₀ i) (mid i))) (fun _ : Fin 1 ↦ Vₘ i)
        physicalMeanEndpointOrder)) ≤ Dy*(1+Real.log (L i))^j₀*(coupling strength (ε i))^2) →
    ∀ᶠ i in l, ∀ o : UnitTorus,
      (μ i).real (physicalRoughKernelGood (hθ i) (R i) (7*z i/8) (V i) o)ᶜ < Real.exp (-(rate*L i*(z i)^2)) := by
  obtain ⟨Bnear,hBnear,c₁,hc₁,hStrict⟩ := exists_eventually_physicalSmallThreshold_screened_strict_uniform_auxiliary_rate_with_margin
    hm hδ hα hstrength hH hC₀ (b := 1) zero_lt_one hk₀
  refine ⟨c₁,hc₁,?_⟩
  intro K rate tailRate hK hrate hrate' hTailRate Ω _ P _ φ W I l ε z u counterterm hε hε₁ hL hz N q
    L r₀ hr₀ r R hR hθ ζ U μ V t start mid ℓ j hℓ hj qₛ qₘ μₛ μₘ Xₛ Vₘ hWin hPast hData hMass
    Aband Dy hAband hDy j₀ hMean hCumulant
  have hL₀ (i : I) : 0 < L i := logCutoff_pos (hε i) (hε₁ i)
  let ρ (i : I) := (L i)^(-(20:ℝ))*R i
  let hρ (i : I) : 0 < ρ i := mul_pos (Real.rpow_pos_of_pos (hL₀ i) _) (hR i)
  let X (i : I) := ordinaryEffectivePath hm (r₀ i)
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
    filter_upwards [hData,hL.eventually_ge_atTop (2:ℝ),hz self_mem_nhdsWithin] with i h hLi hz₀
    exact ⟨hz₀,h.2.2.1,h.1,h.2.1,h.2.2.2.trans (physicalNonlinearPoint_screened_initialClock_le_split hLi)⟩
  obtain ⟨C,D,Dlate,Mmean,hC,hD,hDlate,hMmean,hRates⟩ := exists_eventually_physicalSmallThreshold_window_rates_weak_cutoff
    hm hδ hα hα' hc hA hd ha ha' hB hH hTailRate hz₁ hstrength (J := 1) zero_lt_one hK hk₀ φ W
  have hRates' := hRates ε z u counterterm hε hL N q hWin hPast hScale
  have hClocks : ∀ᶠ i in l, start i = u i-20*Real.log (L i) ∧ r i (start i) = ρ i ∧
      mid i = physicalNonlinearPointSplitTime (u i) ∧
      start i ∈ Icc (t (ℓ i)) (if ℓ i=N i then u i else t (ℓ i+1)) := by
    filter_upwards [hWin,hData,hScale,hL.eventually_ge_atTop (2:ℝ)] with i hW hD' hS hLi
    obtain ⟨_,hsm,hmT,_,_,hv,_,_,hS',_⟩ := physicalSmallThresholdClocks_bounds ha hLi (hr₀ i)
      hW.clock_lower hW.clock_upper
    refine ⟨(hS' hD'.2.2.2).1,(hS' hD'.2.2.2).2,max_eq_right hS.2.2.2.2,hv.1,?_⟩
    by_cases h : ℓ i=N i
    · exact (hsm.trans hmT).trans_eq (if_pos h).symm
    · exact hv.2.trans_eq (if_neg h).symm
  let Vₛ (i : I) := effectivePotential (cutoffGreen m ((ρ i)^2) hm (pow_pos (hρ i) 2)) ∘
    (physicalScreeningOnProduct m hm (U i) (qₛ i)).operator
  have hLinear := eventually_physicalScreenedLinear_reached_data φ W hm hδ hα hc hA ha ha' hH hstrength hK k₀
    ε u counterterm hε hε₁ hL N q hWin hPast (hData.mono fun _ h ↦ ⟨h.2.1,h.2.2.2⟩) hMass
  have hReach := hLinear.mono fun _ h ↦ h.1
  have hGapRawₛ := hLinear.mono fun _ h ↦ h.2.1
  have hGapRaw := hLinear.mono fun _ h ↦ h.2.2.1
  have hRough := hLinear.mono fun _ h ↦ h.2.2.2.1
  have hCov := hLinear.mono fun _ h ↦ h.2.2.2.2
  have hMean' := eventually_physicalSmallThreshold_midpoint_mean φ W hm hδ hα hc hA ha hstrength hAband hDy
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
  have hScales : ∀ᶠ i in l, R i ≤ 1 ∧ 2*Real.pi*R i ≤ 1 ∧ 4*(α*(R i)^2) ≤ 1 ∧
      2*Real.sqrt (4*α) ≤ 1/R i ∧ 0 < ε i ∧ 0 < z i ∧ ζ i ≤ z i ∧ z i ≤ 1 := by
    filter_upwards [hWin,hScale] with i hW hS
    exact ⟨hW.radius_le_half.trans (by norm_num),hW.radius_periodic,hW.heat_time_small,hW.heat_periodic,
      hε i,hS.1,hS.2.2.1,hS.2.1⟩
  let early (i : I) := 2*C*((((e i:ℕ):ℝ)+1)*(M*(1+Real.log (L i)))^4*(z i/Real.sqrt (L i))*
    (1+Real.log (L i))^(2*k₀)+(D+48*Real.exp 1)*(z i)^2*(η i)^2*(1+|Real.log (η i)|+|Real.log (z i)|)^4)
  let late (i : I) := J₂*Dlate*(z i)^2
  let E (i : I) := Real.exp (-(L i*(z i)^2))
  let pEarly (i : I) := ((e i:ℝ)+1)*(8*E i)
  let pLate (i : I) := J₂*(2*E i)
  let Xc (i : I) (x y : UnitTorus) := centeredKernelStatistic (μ i) (F X i x y)
  let Yc (i : I) (x y : UnitTorus) := centeredKernelStatistic (μ i) (F Y i x y)
  let Zc (i : I) (x y : UnitTorus) := centeredKernelStatistic (μ i) (F V i x y)
  obtain ⟨Aerror,hAerror,hBudget⟩ := exists_physicalNonlinearPointSplit_literal_error_budget
    hC hDlate.le hM (J := D+48*Real.exp 1) (by positivity) hJ₁ hJ₂
  have hErr : ∀ᶠ i in l, early i+late i ≤
      Aerror*z i*((1+Real.log (L i))^(2*k₀+5)/Real.sqrt (L i)+z i*(1+|Real.log (z i)|)^4) := by
    filter_upwards [hL.eventually_ge_atTop (1:ℝ),hRates',hScale] with i hLi ht hS
    exact hBudget (k₀ := k₀) (e := e i) (n := n₀) hLi hS.1 ht.1 ht.2.1 ht.2.2.1 (le_refl J₂)
  have hEarlyTail : ∀ᶠ i in l, ∀ x y, (μ i).real {p | early i < |Yc i x y p-Xc i x y p|} ≤ pEarly i := by
    filter_upwards [hRates'] with i ht
    intro x y
    simpa only [one_mul,early,Xc,Yc,pEarly,E] using (ht.2.2.2 x y).1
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
  have hTail := eventually_measure_weighted_scalar_remainder_le_of_split μ L z R hL hz hR hBnear'
    hAerror hstrength hk₀ (hScale.mono fun _ h ↦ h.2.2.1) (2*k₀+5) 4 early late pEarly pLate hErr
    Xc Yc Zc hEarlyTail hLateTail
  have hCount : ∀ᶠ i in l, pEarly i+pLate i ≤ (8*J₁+2*J₂)*L i*E i := by
    filter_upwards [hRates',hL.eventually_ge_atTop (1:ℝ)] with i hi hLi
    have hLog : 1+Real.log (L i) ≤ L i := by
      have h := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hLi)
      linarith only [h]
    have hFirst : ((e i:ℝ)+1) ≤ J₁*L i := hi.2.2.1.trans (mul_le_mul_of_nonneg_left hLog hJ₁)
    have hSecond : J₂ ≤ J₂*L i := le_mul_of_one_le_right hJ₂ hLi
    calc
      _ ≤ (J₁*L i)*(8*E i)+(J₂*L i)*(2*E i) := add_le_add
        (mul_le_mul_of_nonneg_right hFirst (by positivity)) (mul_le_mul_of_nonneg_right hSecond (by positivity))
      _ = _ := by ring
  refine hStrict φ W L R ε (fun _ ↦ A) counterterm z hL₀ hL hR (fun _ ↦ hA) hScales N ℓ hℓ q
    (K := 8*J₁+2*J₂) (by positivity) 1 hrate hrate' hTailRate hReach hGapRawₛ hGapRaw hRough hCov ?_ ?_
  · filter_upwards [hMean'] with i hi
    intro x y hxy
    have h := hi x y hxy
    change |∫ p, (R i)^6*(1+dist x y/R i)^16*(physicalHeatSmoothedKernel (hθ i) (Z i p) (x,y)).re ∂(μ i)|
      ≤ z i/4 at h
    rw [hZ i] at h
    exact h
  · filter_upwards [hTail,hCount,hClocks] with i hi hSum hK
    intro x y hxy
    let w := (1+dist x y/R i)^16
    have hXEq : X i = fun p ↦ Vₛ i (screeningPrefixView (hℓ i) p) :=
      ordinaryEffectivePath_prefix_eq_at_radius hm (hr₀ i) (hρ i) (U i) (q i) (hℓ i)
        (start i) ((mul_comm _ _).trans hK.2.1)
    have hFV : (fun p ↦ w*F V i x y p) = (fun p ↦
        (R i)^6*w*(physicalHeatSmoothedKernel (hθ i) (V i p) (x,y)).re) := by
      funext p
      dsimp only [F]
      ac_rfl
    have hFX : (fun p ↦ w*F X i x y p) = (fun p ↦ (R i)^6*w*
        (physicalHeatSmoothedKernel (hθ i) (Vₛ i (screeningPrefixView (hℓ i) p)) (x,y)).re) := by
      funext p
      dsimp only [F]
      rw [congrFun hXEq p]
      ac_rfl
    have h := (hi x y hxy).trans hSum
    change (μ i).real {p | z i/4 < |w*centeredKernelStatistic (μ i) (F V i x y) p-
      w*centeredKernelStatistic (μ i) (F X i x y) p|} ≤ _ at h
    simp_rw [← centeredKernelStatistic_mul_const] at h
    rw [hFV,hFX] at h
    simpa only [pow_one,one_mul,E] using h

set_option maxHeartbeats 2100000 in
theorem exists_eventually_physicalSmallThreshold_screened_reached_strict
    {m δ α c A d a B H z₁ strength C₀ : ℝ} (hm : 0 < m) (hδ : 0 < δ)
    (hα : 0 < α) (hα' : 2*α < 1) (hc : 0 < c) (hA : 0 ≤ A)
    (hd : 0 < d) (ha : 1 < a) (ha' : Real.log a ≤ Real.log (4/3))
    (hB : 16 ≤ B) (hH : 0 ≤ H) (hz₁ : 0 < z₁) (hstrength : 0 < strength) (hC₀ : 0 ≤ C₀)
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
    let U (i : I) := clampedScreeningInitial hA strength (ε i) (counterterm i)
      (φ.sample W (ε i)) (φ.measurable_sample W (ε i))
    let μ (i : I) := physicalScreeningProductLaw P (L i) (q i)
    let V (i : I) := fun p ↦ effectivePotential (cutoffGreen m ((R i)^2) hm (pow_pos (hR i) 2))
      ((physicalScreeningOnProduct m hm (U i) (q i)).operator p)
    let t (j : ℕ) := (j:ℝ)*Real.log a
    let start (i : I) := max 0 (u i-20*Real.log (L i))
    let mid (i : I) := max 0 (physicalNonlinearPointSplitTime (u i))
    let ℓ (i : I) := screeningClockPrefixIndex t (N i) (start i)
    let j (i : I) := screeningClockPrefixIndex t (N i) (mid i)
    let hℓ (i : I) := screeningClockPrefixIndex_le t (N i) (start i)
    let hj (i : I) := screeningClockPrefixIndex_le t (N i) (mid i)
    let qₛ (i : I) := q i ∘ Fin.castLE (hℓ i)
    let qₘ (i : I) := q i ∘ Fin.castLE (hj i)
    let μₛ (i : I) := physicalScreeningProductLaw P (L i) (qₛ i)
    let μₘ (i : I) := physicalScreeningProductLaw P (L i) (qₘ i)
    let Xₛ (i : I) := ordinaryEffectivePath hm (r₀ i) (physicalScreeningOnProduct m hm (U i) (qₛ i)).operator (start i)
    let Vₘ (i : I) := ordinaryEffectivePath hm (r₀ i) (physicalScreeningValidOnProduct hm (U i) (qₘ i)).operator (mid i)
    (∀ᶠ i in l, PhysicalOrdinaryReachedWindow P hm (hr₀ i) hα (L i) δ a B H (ε i*φ.radius)
      tailRate d 1 (K*ζ i) z₁ (u i) (U i) (q i)) →
    (∀ᶠ i in l, PhysicalOrdinaryPastRough P hm (hr₀ i) hα (L i) a tailRate 1 (ζ i) z₁ (U i) (q i)) →
    (∀ᶠ i in l, ζ i ≤ z i ∧ K*ζ i ≤ z₁ ∧ z i ≤ 1 ∧ 0 ≤ u i-20*Real.log (L i)) →
    (∀ᶠ i in l, ‖(L i:ℂ)*physicalArityFullMass (μₛ i)
      (mul_pos hα (sq_pos_of_pos (mul_pos (hr₀ i) (Real.exp_pos (start i))))) (Xₛ i) 2‖ ≤ C₀) →
    ∀ {Aband Dy : ℝ} (hAband : 0 ≤ Aband) (hDy : 0 ≤ Dy) (j₀ : ℕ),
    (∀ᶠ i in l, |physicalNormalizedMean P (L i) m hm (r₀ i) hA strength (ε i)
      (φ.sample W (ε i)) (φ.measurable_sample W (ε i)) (qₘ i)
      (unitTorusConstantDomain : UnitTorusL2) (counterterm i,mid i)| ≤ Aband*(coupling strength (ε i))^2) →
    (∀ᶠ i in l, ordinaryCumulantNorm 1 (r i (mid i)) (removeCumulantDiagonal (α*cutoffTime (r₀ i) (mid i))
      (physicalRelativeCumulant (μₘ i) (mul_pos hα (cutoffTime_pos (hr₀ i) (mid i))) (fun _ : Fin 1 ↦ Vₘ i)
        physicalMeanEndpointOrder)) ≤ Dy*(1+Real.log (L i))^j₀*(coupling strength (ε i))^2) →
    ∀ᶠ i in l, ∀ o : UnitTorus,
      (μ i).real (physicalRoughKernelGood (hθ i) (R i) (z i) (V i) o)ᶜ < Real.exp (-(rate*L i*(z i)^2)) := by
  obtain ⟨c₁,hc₁,hMain⟩ := exists_eventually_physicalSmallThreshold_screened_reached_strict_with_margin
    hm hδ hα hα' hc hA hd ha ha' hB hH hz₁ hstrength hC₀ hk₀
  refine ⟨c₁,hc₁,?_⟩
  intro K rate tailRate hK hrate hrate' hTailRate Ω _ P _ φ W I l ε z u counterterm hε hε₁ hL hz N q
    L r₀ hr₀ r R hR hθ ζ U μ V t start mid ℓ j hℓ hj qₛ qₘ μₛ μₘ Xₛ Vₘ hWin hPast hData hMass
    Aband Dy hAband hDy j₀ hMean hCumulant
  have hMargin := hMain hK hrate hrate' hTailRate φ W ε z u counterterm hε hε₁ hL hz N q
    hWin hPast hData hMass hAband hDy j₀ hMean hCumulant
  filter_upwards [hMargin,hz self_mem_nhdsWithin] with i hi hz₀
  intro o
  have hz' : 0 < z i := hz₀
  exact (measureReal_physicalRoughKernelBad_antitone (μ i) (hθ i) (V i) o
    (show 7*z i/8 ≤ z i by linarith only [hz'])).trans_lt (hi o)

end FixedMass
