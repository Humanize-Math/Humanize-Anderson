import FixedMass.PhysicalSmallThresholdReached
import FixedMass.PhysicalTerminalReachedWindow
import FixedMass.PhysicalTerminalOrdinaryEarlierPrefix
import FixedMass.PhysicalTerminalPastRough
import FixedMass.PhysicalSmallThresholdCovariance

/-! The small-threshold improvement at an actual reached stage of the
physical counterterm shooter. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass ENNReal Interval Topology

noncomputable section
namespace FixedMass

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 3500 in
theorem exists_eventually_physicalTerminalSmallThreshold_continuation_with_margin_uniform
    {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1/4) :
    ∃ B₀ : ℝ, 16 ≤ B₀ ∧
    ∀ {B : ℝ} (hBwidth : B₀ ≤ B) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {c a α A d strength Bmass z₁ : ℝ} {k₀ : ℕ}
      (hc : 0 < c) (ha : 1 < a) (ha' : Real.log a ≤ Real.log (4/3)) (hα : 0 < α) (hα' : α ≤ 1/4)
      (hA : 0 < A) (hStep : a^2 ≤ 1+δ/2) (hSize : A*c^2 ≤ 1/8) (hd : 0 < d)
      (hStrength : 0 < strength) (hCrit : strength < lambdaCritical) (hBmass : (discriminant strength)⁻¹ < Bmass)
      (hz₁ : 0 < z₁) (hk₀ : 1 ≤ k₀)
      (e₃ : Fin 3 × Bool ≃ Fin ((2*3-1)+1)) (e₄ : Fin 4 × Bool ≃ Fin ((2*4-1)+1)),
    ∃ rateMax > 0, ∀ {S Aband K rate tailRate : ℝ}, 0 ≤ S → 0 ≤ Aband → 1 ≤ K → 0 < rate → rate ≤ rateMax → 0 < tailRate →
    ∀ {I : Type*} {l : Filter I} (ε C u z : I → ℝ) (i : I → ℕ)
      (hε : ∀ k, 0 < ε k) (hε₁ : ∀ k, ε k < 1)
      (hCutoff : Tendsto ε l cutoffFilter) (hz : Tendsto z l (𝓝[>] (0:ℝ)))
      (tailConstant zMin zMax weakLower weakRate : I → ℝ) (rareRate : I → ℕ → ℝ)
      (momentBefore momentJump : I → ℕ → ℝ → Prop),
    let L (k : I) := logCutoff (ε k)
    let r₀ (k : I) := c*ε k
    let hr₀ (k : I) := mul_pos hc (hε k)
    let n (k : I) := screeningCount (r₀ k) a (terminalPhysicalRadius (ε k))
    let q (k : I) := geometricScreeningSteps (rFinal := terminalPhysicalRadius (ε k)) (hr₀ k) ha B δ
    let s (k : I) := physicalTerminalShootingClock a (terminalPhysicalClock c (ε k))
    let data (k : I) := physicalContinuationData P (L k) m hm (hr₀ k) hα hA.le strength (ε k)
      (φ.sample W (ε k)) (φ.measurable_sample W (ε k)) (q k) (s k) (unitTorusConstantDomain : UnitTorusL2)
        Aband (tailConstant k) (zMin k) (zMax k) (weakLower k) (weakRate k) (rareRate k)
        (momentBefore k) (momentJump k) (C k)
    (∀ k, i k ≤ n k) → (∀ k, u k ∈ Icc (0:ℝ) 1) →
    (∀ᶠ k in l, let ζ := roughThreshold strength (L k) k₀;
      |C k| * (r₀ k)^2 ≤ S*(coupling strength (ε k))^2 ∧
      zMin k ≤ ζ ∧ z₁ ≤ zMax k ∧ weakLower k ≤ K*ζ ∧ ζ ≤ z k ∧
      tailRate ≤ tailConstant k ∧ tailRate ≤ weakRate k ∧ (∀ j < n k, d ≤ rareRate k j)) →
    (∀ᶠ k in l, (data k).StrictRough ((data k).tailBefore 0 0) ∧
      (∀ j ≤ n k, (data k).History j → (data k).Rough ((data k).tailBefore j 0) →
        ∀ w ∈ Icc (0:ℝ) 1, (data k).weakBefore j w) ∧
      (data k).History (i k) ∧ (data k).MeanPrefix (i k) (u k)) →
    ∀ᶠ k in l, (data k).tailBefore (i k) (u k) (7*z k/8) < Real.exp (-(rate*L k*(z k)^2)) := by
  obtain ⟨B₁,hB₁,hWindow⟩ := exists_eventually_physicalTerminalReachedWindow hm hδ hδsmall
  obtain ⟨B₂,hB₂,hEarlier⟩ := exists_eventually_physicalTerminalOrdinaryEarlier_control_on_prefix hm hδ hδsmall
  refine ⟨max B₁ B₂,hB₁.trans (le_max_left _ _),?_⟩
  intro B hBwidth Ω _ P _ φ W c a α A d strength Bmass z₁ k₀ hc ha ha' hα hα'
    hA hStep hSize hd hStrength hCrit hBmass hz₁ hk₀ e₃ e₄
  have hBwidth₁ := (le_max_left B₁ B₂).trans hBwidth
  have hBwidth₂ := (le_max_right B₁ B₂).trans hBwidth
  have hB : 16 ≤ B := hB₁.trans hBwidth₁
  have hBnonneg : 0 ≤ B := (by norm_num : (0:ℝ)≤16).trans hB
  have hα₂ : 2*α < 1 := by linarith only [hα']
  let H := (5/2)*B*(a/(a-1))+φ.radius/c
  have hWin := hWindow hBwidth₁ φ W hc ha hα hA.le hStep hSize strength
  have hH : 0 ≤ H := hWin.1
  have hC₀ : 0 ≤ Bmass*strength^2 :=
    mul_nonneg ((inv_pos.mpr (discriminant_pos hStrength hCrit)).le.trans hBmass.le) (sq_nonneg _)
  obtain ⟨c₁,hc₁,hStrict⟩ := exists_eventually_physicalSmallThreshold_reached_strict_with_margin_uniform hm hδ hδsmall
    hα hα₂ hc hA hSize hd ha ha' hB hH hz₁ hStrength hC₀ hk₀
  refine ⟨c₁,hc₁,?_⟩
  intro S Aband K rate tailRate hS hAband hK hrate hrate' hTailRate I l ε C u z i hε hε₁ hCutoff hz tailConstant zMin zMax weakLower weakRate
    rareRate momentBefore momentJump L r₀ hr₀ n q s data hi hu hParRaw hHistory
  obtain ⟨j₀,D,hD,hEarly⟩ := hEarlier hBwidth₂ φ W hc ha hα hα' hA hStep hSize hd hTailRate hStrength
    hCrit hBmass hk₀ e₃ e₄ hS hAband
  have hL : Tendsto L l atTop := tendsto_logCutoff_atTop.comp hCutoff
  have hCut0 : Tendsto ε l (𝓝 (0:ℝ)) := hCutoff.mono_right nhdsWithin_le_nhds
  have hCoupling : Tendsto (fun k ↦ coupling strength (ε k)) l (𝓝 0) :=
    (coupling_tendsto_real_cutoff_zero strength).comp hCutoff
  have hSmall : Tendsto (fun k ↦ S*(coupling strength (ε k))^2) l (𝓝 0) := by
    simpa only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] using (hCoupling.pow 2).const_mul S
  have hClear : Tendsto (fun k ↦ ε k*(2*(φ.radius+3))) l (𝓝 0) := by
    simpa only [zero_mul] using hCut0.mul_const (2*(φ.radius+3))
  let T (k : I) := s k (i k)+(s k (i k+1)-s k (i k))*u k
  let Q (k : I) := physicalScreeningPrefixes (q k) ⟨r₀ k,hr₀ k,B*r₀ k,δ⟩
  let q' (k : I) := q k ∘ Fin.castLE (hi k)
  let U (k : I) := clampedScreeningInitial hA.le strength (ε k) (C k) (φ.sample W (ε k)) (φ.measurable_sample W (ε k))
  let ζ (k : I) := roughThreshold strength (L k) k₀
  let t (j : ℕ) := (j:ℝ)*Real.log a
  let r (k : I) (v : ℝ) := r₀ k*Real.exp v
  let start (k : I) := max 0 (T k-20*Real.log (L k))
  let mid (k : I) := max 0 (physicalNonlinearPointSplitTime (T k))
  let ℓ (k : I) := screeningClockPrefixIndex t (i k) (start k)
  let j (k : I) := screeningClockPrefixIndex t (i k) (mid k)
  let hℓ (k : I) := screeningClockPrefixIndex_le t (i k) (start k)
  let hj (k : I) := screeningClockPrefixIndex_le t (i k) (mid k)
  let qₛ (k : I) := q' k ∘ Fin.castLE (hℓ k)
  let qₘ (k : I) := q' k ∘ Fin.castLE (hj k)
  have hCasts (k : I) (p : ℕ) (hp : p ≤ i k) : q' k ∘ Fin.castLE hp = Q k p := by
    change (q k ∘ Fin.castLE (hi k)) ∘ Fin.castLE hp = physicalScreeningPrefixes (q k) _ p
    rw [physicalScreeningPrefixes_of_le (q k) _ (hp.trans (hi k))]
    funext x
    exact congrArg (q k) (Fin.ext rfl)
  have hζNonneg : ∀ᶠ k in l, 0 ≤ ζ k := by
    filter_upwards [hL.eventually_ge_atTop (1:ℝ)] with k hLi
    unfold ζ roughThreshold
    exact mul_nonneg (mul_nonneg hStrength.le (Real.rpow_nonneg (zero_le_one.trans hLi) _))
      (pow_nonneg (add_nonneg zero_le_one (Real.log_nonneg hLi)) _)
  have hKz : Tendsto (fun k ↦ K*z k) l (𝓝 0) := by
    simpa only [mul_zero] using (hz.mono_right nhdsWithin_le_nhds).const_mul K
  have hPar : ∀ᶠ k in l, |C k| * (r₀ k)^2 ≤ S*(coupling strength (ε k))^2 ∧
      zMin k ≤ ζ k ∧ ζ k ≤ z₁ ∧ K*ζ k ≤ z₁ ∧ z₁ ≤ zMax k ∧ weakLower k ≤ K*ζ k ∧ ζ k ≤ z k ∧
      tailRate ≤ tailConstant k ∧ tailRate ≤ weakRate k ∧ (∀ j < n k, d ≤ rareRate k j) := by
    filter_upwards [hParRaw,hζNonneg,hKz.eventually_le_const hz₁] with k hP hζ hSz
    obtain ⟨hCB,hMin,hZmax,hWeakLo,hZ,hTail,hWeakRate,hRare⟩ := hP
    have hMid := (mul_le_mul_of_nonneg_left hZ (zero_le_one.trans hK)).trans hSz
    exact ⟨hCB,hMin,(le_mul_of_one_le_left hζ hK).trans hMid,hMid,hZmax,hWeakLo,hZ,hTail,hWeakRate,hRare⟩
  have hClock := hCutoff.eventually (eventually_physicalTerminalShootingClock_geometry φ hc ha hα hδ hBnonneg hStep)
  have hGeom := hCutoff.eventually (eventually_physicalTerminalSchedule_geometry φ hc ha hα hδ hBnonneg hStep)
  have hReached : ∀ᶠ k in l, PhysicalOrdinaryReachedWindow P hm (hr₀ k) hα (L k) δ a B H
      (ε k*φ.radius) tailRate d 1 (K*ζ k) z₁ (T k) (U k) (q' k) := by
    filter_upwards [hCutoff.eventually hWin.2,hPar,hHistory,hSmall.eventually_le_const (by norm_num : (0:ℝ)<1/8),
      hClock,hζNonneg] with k hW hP hH' hs hG hζ
    obtain ⟨hCB,hMin,hCap,hWeakCap,hZmax,hWeakLo,_,hTail,hWeakRate,hRare⟩ := hP
    have hNext := physicalContinuationData_nextTail P (L k) m hm (hr₀ k) hα hA.le strength (ε k)
      (φ.sample W (ε k)) (φ.measurable_sample W (ε k)) (q k) (s k)
      (unitTorusConstantDomain : UnitTorusL2) ((hG (hε k)).2.2.2.2.2.2.1)
      Aband (tailConstant k) (zMin k) (zMax k) (weakLower k) (weakRate k) (rareRate k)
      (momentBefore k) (momentJump k) (C k)
    have hWeak : ∀ w ∈ Icc (0:ℝ) (u k), (data k).weakBefore (i k) w := fun w hw ↦
      hH'.2.1 (i k) (hi k) hH'.2.2.1 ((data k).rough_entry_of_history hH'.1 hNext hH'.2.2.1) w
        ⟨hw.1,hw.2.trans (hu k).2⟩
    exact hW (hε k) (C k) (hCB.trans hs) Aband (tailConstant k) (zMin k) (zMax k) (weakLower k) (weakRate k)
      (rareRate k) (momentBefore k) (momentJump k) (i k) (hi k) (u k) (hu k)
      (hMin.trans (le_mul_of_one_le_left hζ hK)) hWeakCap hZmax hWeakLo hTail hWeakRate
      (fun p hp ↦ hRare p (hp.trans_le (hi k))) hH'.2.2.1 hH'.2.2.2 hWeak
  have hPast : ∀ᶠ k in l, PhysicalOrdinaryPastRough P hm (hr₀ k) hα (L k) a tailRate 1 (ζ k) z₁ (U k) (q' k) := by
    filter_upwards [hPar,hHistory,hGeom,hL.eventually_ge_atTop (0:ℝ)] with k hP hH' hG hL₀
    obtain ⟨_,hMin,_,_,hZmax,_,_,hTail,_,_⟩ := hP
    obtain ⟨_,_,_,_,_,_,_,_,_,hn,_,_,_,_,_,_,_⟩ := hG (hε k)
    intro p hp v w hv hw
    have h := physicalContinuationData_geometric_past_rough P hL₀ hm (hr₀ k) hα hA.le ha strength (C k)
      (φ.sample W (ε k)) (φ.measurable_sample W (ε k)) (q k) hn Aband (tailConstant k) (zMin k) (zMax k)
      (weakLower k) (weakRate k) (rareRate k) (momentBefore k) (momentJump k) (hi k) hTail hH'.2.2.1 p hp v w
      hv ⟨hMin.trans hw.1,hw.2.trans hZmax⟩
    simpa only [one_mul] using h
  have hScale : ∀ᶠ k in l, ε k*(2*(φ.radius+3)) < 1 ∧ |C k| * (r₀ k)^2 ≤ 1/8 ∧
      |C k| * (r₀ k)^2 ≤ S*coupling strength (ε k)^2 ∧ coupling strength (ε k) ≤ 1 ∧
      ζ k ≤ z k ∧ K*ζ k ≤ z₁ ∧ z k ≤ 1 := by
    filter_upwards [hClear.eventually_lt_const zero_lt_one,hSmall.eventually_le_const (by norm_num : (0:ℝ)<1/8),
      hCoupling.eventually_le_const zero_lt_one,(hz.mono_right nhdsWithin_le_nhds).eventually_le_const zero_lt_one,hPar] with
      k hCl hS' hG hz' hP
    obtain ⟨hCB,_,_,hWeakCap,_,_,hZ,_,_,_⟩ := hP
    exact ⟨hCl,hCB.trans hS',hCB,hG,hZ,hWeakCap,hz'⟩
  have hEarlier' : ∀ᶠ k in l, ∀ p < i k, ∀ v ∈ Icc (t p) (t (p+1)),
      let μₚ := physicalScreeningProductLaw P (L k) (Q k p)
      let Uₚ := physicalScreeningValidOnProduct hm (U k) (Q k p)
      let Vₚ := ordinaryEffectivePath hm (r₀ k) Uₚ.operator v
      let Xₚ := ordinaryEffectivePath hm (r₀ k) (physicalScreeningOnProduct m hm (U k) (Q k p)).operator v
      |physicalNormalizedMean P (L k) m hm (r₀ k) hA.le strength (ε k) (φ.sample W (ε k))
        (φ.measurable_sample W (ε k)) (Q k p) (unitTorusConstantDomain : UnitTorusL2) (C k,v)| ≤
        Aband*(coupling strength (ε k))^2 ∧
      ordinaryCumulantNorm 1 (r k v) (removeCumulantDiagonal (α*cutoffTime (r₀ k) v)
        (physicalRelativeCumulant μₚ (mul_pos hα (cutoffTime_pos (hr₀ k) v)) (fun _ : Fin 1 ↦ Vₚ)
          physicalMeanEndpointOrder)) ≤ D*(1+Real.log (L k))^j₀*(coupling strength (ε k))^2 ∧
      ‖(L k:ℂ)*physicalArityFullMass μₚ (mul_pos hα (sq_pos_of_pos (mul_pos (hr₀ k) (Real.exp_pos v)))) Xₚ 2‖
        ≤ Bmass*strength^2 := by
    filter_upwards [hCutoff.eventually hEarly,hPar,hHistory,hClock,hL.eventually_ge_atTop (0:ℝ)] with
      k hE hP hH' hG hL₀
    intro p hp v hv μₚ Uₚ Vₚ Xₚ
    obtain ⟨hCB,hMin,hCap,hWeakCap,hZmax,hWeakLo,_,hTail,hWeakRate,hRare⟩ := hP
    let d' := physicalContinuationData P (L k) m hm (hr₀ k) hα hA.le strength (ε k)
      (φ.sample W (ε k)) (φ.measurable_sample W (ε k)) (q k) (s k) (unitTorusConstantDomain : UnitTorusL2)
        Aband (tailConstant k) (zMin k) (zMax k) (ζ k) tailRate (rareRate k) (momentBefore k) (momentJump k) (C k)
    have hWeakPast : ∀ b ≤ p, d'.History b → d'.Rough (d'.tailBefore b 0) →
        ∀ w ∈ Icc (0:ℝ) 1, d'.weakBefore b w := by
      intro b hb hHist hEntry w hw x hx
      change (data k).tailBefore b w x ≤ Real.exp (-(tailRate*L k*x^2))
      refine continuation_tail_of_completed_interval (data k) (hb.trans_lt hp) hH'.2.2.1 hw hMin hL₀
        hTail hWeakRate ?_ x hx
      intro y hy
      have hy' : weakLower k ≤ y := hWeakLo.trans (hWeakCap.trans (hZmax.trans hy))
      exact hH'.2.1 b (hb.trans (hp.le.trans (hi k))) hHist hEntry w hw y hy'
    have hHistPast : d'.History p := fun b hb ↦ hH'.2.2.1 b (hb.trans hp)
    have hMeanPast : d'.MeanPrefix p 1 := ContinuationData.meanPrefix_earlier hH'.2.2.2 hp
    have hpN := hp.le.trans (hi k)
    have hsp₁ : s k (p+1) = t (p+1) := (hG (hε k)).2.2.2.1 (p+1) (hp.trans_le (hi k))
    have hT₁ : s k p+(s k (p+1)-s k p)*1 = t (p+1) := by
      calc
        _ = s k (p+1) := by ring
        _ = _ := hsp₁
    have hv' : v ∈ Icc (t p) (if p=p then s k p+(s k (p+1)-s k p)*(1:ℝ) else t (p+1)) :=
      ⟨hv.1,hv.2.trans_eq ((if_pos rfl).trans hT₁).symm⟩
    have h := hE (hε k) (C k) hCB (tailConstant k) (zMin k) (zMax k) (ζ k) tailRate
      (rareRate k) (momentBefore k) (momentJump k) ⟨hMin,hCap.trans hZmax⟩ le_rfl hTail le_rfl hRare hH'.1
      p hpN 1 ⟨zero_le_one,le_rfl⟩ hWeakPast hHistPast hMeanPast p le_rfl v hv'
    have hClockR : Real.exp v*r₀ k = r k v := mul_comm _ _
    refine ⟨h.2.1,?_,?_⟩
    · have hY := h.2.2.1
      change ordinaryCumulantNorm 1 (Real.exp v*r₀ k) (removeCumulantDiagonal (α*cutoffTime (r₀ k) v)
        (physicalRelativeCumulant μₚ (mul_pos hα (cutoffTime_pos (hr₀ k) v)) (fun _ : Fin 1 ↦ Vₚ)
          physicalMeanEndpointOrder)) ≤ D*(1+Real.log (L k))^j₀*(coupling strength (ε k))^2 at hY
      rw [hClockR] at hY
      exact hY
    · have hTime := physicalArityFullMass_congr_radius_time μₚ hα (mul_pos (Real.exp_pos v) (hr₀ k))
        (mul_pos (hr₀ k) (Real.exp_pos v)) hClockR Xₚ 2
      exact Eq.mp (congrArg (fun z : ℂ ↦ ‖(L k:ℂ)*z‖ ≤ Bmass*strength^2) hTime) h.2.2.2
  have hEarlierAt : ∀ᶠ k in l,
      (0 ≤ T k-20*Real.log (L k) → ℓ k < i k ∧ start k ∈ Icc (t (ℓ k)) (t (ℓ k+1))) ∧
      (0 ≤ physicalNonlinearPointSplitTime (T k) → j k < i k ∧ mid k ∈ Icc (t (j k)) (t (j k+1))) := by
    filter_upwards [hReached,hL.eventually_ge_atTop (2:ℝ)] with k hW hLi
    obtain ⟨_,_,_,_,_,hs,hm,_⟩ := physicalSmallThresholdClocks_bounds ha hLi (hr₀ k)
      hW.clock_lower hW.clock_upper
    have hEarlier := physicalSmallThreshold_midpoint_idx_lt ha ha' hLi (hr₀ k) hW.clock_lower hW.clock_upper
    exact ⟨fun h ↦ ⟨(hEarlier (h.trans (physicalNonlinearPoint_screened_initialClock_le_split hLi))).1,hs⟩,
      fun h ↦ ⟨(hEarlier h).2,hm⟩⟩
  have hMassAtStart : ∀ᶠ k in l, 0 ≤ T k-20*Real.log (L k) →
      ‖(L k:ℂ)*physicalArityFullMass (physicalScreeningProductLaw P (L k) (qₛ k))
        (mul_pos hα (sq_pos_of_pos (mul_pos (hr₀ k) (Real.exp_pos (start k)))))
        (ordinaryEffectivePath hm (r₀ k) (physicalScreeningOnProduct m hm (U k) (qₛ k)).operator (start k)) 2‖
      ≤ Bmass*strength^2 := by
    filter_upwards [hEarlier',hEarlierAt] with k h hA'
    intro hSplit
    have hQ : qₛ k = Q k (ℓ k) := hCasts k (ℓ k) (hℓ k)
    rw [hQ]
    exact (h (ℓ k) (hA'.1 hSplit).1 (start k) (hA'.1 hSplit).2).2.2
  have hMeanAtMid : ∀ᶠ k in l, 0 ≤ physicalNonlinearPointSplitTime (T k) →
      |physicalNormalizedMean P (L k) m hm (r₀ k) hA.le strength (ε k)
        (φ.sample W (ε k)) (φ.measurable_sample W (ε k)) (qₘ k)
        (unitTorusConstantDomain : UnitTorusL2) (C k,mid k)| ≤ Aband*(coupling strength (ε k))^2 := by
    filter_upwards [hEarlier',hEarlierAt] with k h hA'
    intro hSplit
    have hQ : qₘ k = Q k (j k) := hCasts k (j k) (hj k)
    rw [hQ]
    exact (h (j k) (hA'.2 hSplit).1 (mid k) (hA'.2 hSplit).2).1
  have hYAtMid : ∀ᶠ k in l, 0 ≤ physicalNonlinearPointSplitTime (T k) →
      ordinaryCumulantNorm 1 (r k (mid k)) (removeCumulantDiagonal (α*cutoffTime (r₀ k) (mid k))
        (physicalRelativeCumulant (physicalScreeningProductLaw P (L k) (qₘ k))
          (mul_pos hα (cutoffTime_pos (hr₀ k) (mid k))) (fun _ : Fin 1 ↦ ordinaryEffectivePath hm (r₀ k)
            (physicalScreeningValidOnProduct hm (U k) (qₘ k)).operator (mid k)) physicalMeanEndpointOrder))
      ≤ D*(1+Real.log (L k))^j₀*(coupling strength (ε k))^2 := by
    filter_upwards [hEarlier',hEarlierAt] with k h hA'
    intro hSplit
    have hQ : qₘ k = Q k (j k) := hCasts k (j k) (hj k)
    rw [hQ]
    exact (h (j k) (hA'.2 hSplit).1 (mid k) (hA'.2 hSplit).2).2.1
  have hRoute := hStrict hS hK hrate hrate' hTailRate φ W (I := I) (l := l) ε z T C hε hε₁ hL hz i q'
    hReached hPast hScale hMassAtStart hAband hD j₀ hMeanAtMid hYAtMid
  filter_upwards [hRoute] with k h
  have hB' := h 0
  change (if h : i k ≤ n k then physicalOrdinaryRoughTail P (L k) m hm (hr₀ k) hα (U k)
    (q k ∘ Fin.castLE h) (T k) (7*z k/8) else 0) < _
  rw [dif_pos (hi k),physicalOrdinaryRoughTail_eq_at_cutoff]
  exact hB'

set_option maxHeartbeats 4700000 in
set_option maxRecDepth 3500 in
theorem exists_eventually_physicalTerminalSmallThreshold_continuation_with_margin
    {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1/4) :
    ∃ B₀ : ℝ, 16 ≤ B₀ ∧
    ∀ {B : ℝ} (hBwidth : B₀ ≤ B) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {c a α A d strength Bmass S Aband z₁ : ℝ} {k₀ : ℕ}
      (hc : 0 < c) (ha : 1 < a) (ha' : Real.log a ≤ Real.log (4/3)) (hα : 0 < α) (hα' : α ≤ 1/4)
      (hA : 0 < A) (hStep : a^2 ≤ 1+δ/2) (hSize : A*c^2 ≤ 1/8) (hd : 0 < d)
      (hStrength : 0 < strength) (hCrit : strength < lambdaCritical) (hBmass : (discriminant strength)⁻¹ < Bmass)
      (hS : 0 ≤ S) (hAband : 0 ≤ Aband) (hz₁ : 0 < z₁) (hk₀ : 1 ≤ k₀)
      (e₃ : Fin 3 × Bool ≃ Fin ((2*3-1)+1)) (e₄ : Fin 4 × Bool ≃ Fin ((2*4-1)+1)),
    ∃ rateMax > 0, ∀ {K rate tailRate : ℝ}, 1 ≤ K → 0 < rate → rate ≤ rateMax → 0 < tailRate →
    ∀ {I : Type*} {l : Filter I} (ε C u z : I → ℝ) (i : I → ℕ)
      (hε : ∀ k, 0 < ε k) (hε₁ : ∀ k, ε k < 1)
      (hCutoff : Tendsto ε l cutoffFilter) (hz : Tendsto z l (𝓝[>] (0:ℝ)))
      (tailConstant zMin zMax weakLower weakRate : I → ℝ) (rareRate : I → ℕ → ℝ)
      (momentBefore momentJump : I → ℕ → ℝ → Prop),
    let L (k : I) := logCutoff (ε k)
    let r₀ (k : I) := c*ε k
    let hr₀ (k : I) := mul_pos hc (hε k)
    let n (k : I) := screeningCount (r₀ k) a (terminalPhysicalRadius (ε k))
    let q (k : I) := geometricScreeningSteps (rFinal := terminalPhysicalRadius (ε k)) (hr₀ k) ha B δ
    let s (k : I) := physicalTerminalShootingClock a (terminalPhysicalClock c (ε k))
    let data (k : I) := physicalContinuationData P (L k) m hm (hr₀ k) hα hA.le strength (ε k)
      (φ.sample W (ε k)) (φ.measurable_sample W (ε k)) (q k) (s k) (unitTorusConstantDomain : UnitTorusL2)
        Aband (tailConstant k) (zMin k) (zMax k) (weakLower k) (weakRate k) (rareRate k)
        (momentBefore k) (momentJump k) (C k)
    (∀ k, i k ≤ n k) → (∀ k, u k ∈ Icc (0:ℝ) 1) →
    (∀ᶠ k in l, let ζ := roughThreshold strength (L k) k₀;
      |C k| * (r₀ k)^2 ≤ S*(coupling strength (ε k))^2 ∧
      zMin k ≤ ζ ∧ z₁ ≤ zMax k ∧ weakLower k ≤ K*ζ ∧ ζ ≤ z k ∧
      tailRate ≤ tailConstant k ∧ tailRate ≤ weakRate k ∧ (∀ j < n k, d ≤ rareRate k j)) →
    (∀ᶠ k in l, (data k).StrictRough ((data k).tailBefore 0 0) ∧
      (∀ j ≤ n k, (data k).History j → (data k).Rough ((data k).tailBefore j 0) →
        ∀ w ∈ Icc (0:ℝ) 1, (data k).weakBefore j w) ∧
      (data k).History (i k) ∧ (data k).MeanPrefix (i k) (u k)) →
    ∀ᶠ k in l, (data k).tailBefore (i k) (u k) (7*z k/8) < Real.exp (-(rate*L k*(z k)^2)) := by
  obtain ⟨B₀,hB₀,hBound⟩ := exists_eventually_physicalTerminalSmallThreshold_continuation_with_margin_uniform hm hδ hδsmall
  refine ⟨B₀,hB₀,?_⟩
  intro B hBwidth Ω _ P _ φ W c a α A d strength Bmass S Aband z₁ k₀ hc ha ha' hα hα'
    hA hStep hSize hd hStrength hCrit hBmass hS hAband hz₁ hk₀ e₃ e₄
  obtain ⟨cap,hcap,hApply⟩ := hBound hBwidth φ W hc ha ha' hα hα' hA hStep hSize hd
    hStrength hCrit hBmass hz₁ hk₀ e₃ e₄
  exact ⟨cap,hcap,fun {K rate tailRate} ↦ hApply (K := K) (rate := rate) (tailRate := tailRate) hS hAband⟩

set_option maxHeartbeats 2600000 in
theorem exists_eventually_physicalTerminalSmallThreshold_continuation
    {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1/4) :
    ∃ B₀ : ℝ, 16 ≤ B₀ ∧
    ∀ {B : ℝ} (hBwidth : B₀ ≤ B) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {c a α A d strength Bmass S Aband z₁ : ℝ} {k₀ : ℕ}
      (hc : 0 < c) (ha : 1 < a) (ha' : Real.log a ≤ Real.log (4/3)) (hα : 0 < α) (hα' : α ≤ 1/4)
      (hA : 0 < A) (hStep : a^2 ≤ 1+δ/2) (hSize : A*c^2 ≤ 1/8) (hd : 0 < d)
      (hStrength : 0 < strength) (hCrit : strength < lambdaCritical) (hBmass : (discriminant strength)⁻¹ < Bmass)
      (hS : 0 ≤ S) (hAband : 0 ≤ Aband) (hz₁ : 0 < z₁) (hk₀ : 1 ≤ k₀)
      (e₃ : Fin 3 × Bool ≃ Fin ((2*3-1)+1)) (e₄ : Fin 4 × Bool ≃ Fin ((2*4-1)+1)),
    ∃ rateMax > 0, ∀ {K rate tailRate : ℝ}, 1 ≤ K → 0 < rate → rate ≤ rateMax → 0 < tailRate →
    ∀ {I : Type*} {l : Filter I} (ε C u z : I → ℝ) (i : I → ℕ)
      (hε : ∀ k, 0 < ε k) (hε₁ : ∀ k, ε k < 1)
      (hCutoff : Tendsto ε l cutoffFilter) (hz : Tendsto z l (𝓝[>] (0:ℝ)))
      (tailConstant zMin zMax weakLower weakRate : I → ℝ) (rareRate : I → ℕ → ℝ)
      (momentBefore momentJump : I → ℕ → ℝ → Prop),
    let L (k : I) := logCutoff (ε k)
    let r₀ (k : I) := c*ε k
    let hr₀ (k : I) := mul_pos hc (hε k)
    let n (k : I) := screeningCount (r₀ k) a (terminalPhysicalRadius (ε k))
    let q (k : I) := geometricScreeningSteps (rFinal := terminalPhysicalRadius (ε k)) (hr₀ k) ha B δ
    let s (k : I) := physicalTerminalShootingClock a (terminalPhysicalClock c (ε k))
    let data (k : I) := physicalContinuationData P (L k) m hm (hr₀ k) hα hA.le strength (ε k)
      (φ.sample W (ε k)) (φ.measurable_sample W (ε k)) (q k) (s k) (unitTorusConstantDomain : UnitTorusL2)
        Aband (tailConstant k) (zMin k) (zMax k) (weakLower k) (weakRate k) (rareRate k)
        (momentBefore k) (momentJump k) (C k)
    (∀ k, i k ≤ n k) → (∀ k, u k ∈ Icc (0:ℝ) 1) →
    (∀ᶠ k in l, let ζ := roughThreshold strength (L k) k₀;
      |C k| * (r₀ k)^2 ≤ S*(coupling strength (ε k))^2 ∧
      zMin k ≤ ζ ∧ z₁ ≤ zMax k ∧ weakLower k ≤ K*ζ ∧ ζ ≤ z k ∧
      tailRate ≤ tailConstant k ∧ tailRate ≤ weakRate k ∧ (∀ j < n k, d ≤ rareRate k j)) →
    (∀ᶠ k in l, (data k).StrictRough ((data k).tailBefore 0 0) ∧
      (∀ j ≤ n k, (data k).History j → (data k).Rough ((data k).tailBefore j 0) →
        ∀ w ∈ Icc (0:ℝ) 1, (data k).weakBefore j w) ∧
      (data k).History (i k) ∧ (data k).MeanPrefix (i k) (u k)) →
    ∀ᶠ k in l, (data k).tailBefore (i k) (u k) (z k) < Real.exp (-(rate*L k*(z k)^2)) := by
  obtain ⟨B₀,hB₀,hMain⟩ := exists_eventually_physicalTerminalSmallThreshold_continuation_with_margin hm hδ hδsmall
  refine ⟨B₀,hB₀,?_⟩
  intro B hBwidth Ω _ P _ φ W c a α A d strength Bmass S Aband z₁ k₀ hc ha ha' hα hα'
    hA hStep hSize hd hStrength hCrit hBmass hS hAband hz₁ hk₀ e₃ e₄
  obtain ⟨rateMax,hrateMax,hBound⟩ := hMain hBwidth φ W hc ha ha' hα hα'
    hA hStep hSize hd hStrength hCrit hBmass hS hAband hz₁ hk₀ e₃ e₄
  refine ⟨rateMax,hrateMax,?_⟩
  intro K rate tailRate hK hrate hrate' hTailRate I l ε C u z i hε hε₁ hCutoff hz tailConstant zMin zMax weakLower weakRate
    rareRate momentBefore momentJump L r₀ hr₀ n q s data hi hu hPar hHistory
  have hMargin := hBound hK hrate hrate' hTailRate ε C u z i hε hε₁ hCutoff hz tailConstant zMin zMax weakLower
    weakRate rareRate momentBefore momentJump hi hu hPar hHistory
  filter_upwards [hMargin,hz self_mem_nhdsWithin] with k h hz₀
  have hz' : 0 < z k := hz₀
  let T := s k (i k)+(s k (i k+1)-s k (i k))*u k
  let U := clampedScreeningInitial hA.le strength (ε k) (C k) (φ.sample W (ε k)) (φ.measurable_sample W (ε k))
  change (if hj : i k ≤ n k then physicalOrdinaryRoughTail P (L k) m hm (hr₀ k) hα U
    (q k ∘ Fin.castLE hj) T (7*z k/8) else 0) < _ at h
  change (if hj : i k ≤ n k then physicalOrdinaryRoughTail P (L k) m hm (hr₀ k) hα U
    (q k ∘ Fin.castLE hj) T (z k) else 0) < _
  rw [dif_pos (hi k),physicalOrdinaryRoughTail_eq_at_cutoff] at h ⊢
  exact (measureReal_physicalRoughKernelBad_antitone _ _ _ _
    (show 7*z k/8 ≤ z k by linarith only [hz'])).trans_lt h

end FixedMass
