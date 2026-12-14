import FixedMass.PhysicalEarlyGeometricPointBounds
import FixedMass.PhysicalLateGeometricPointBounds
import FixedMass.PhysicalSmallThresholdWeakCutoff

/-! The two manuscript clocks and the ordinary interval estimates on
the same physical configuration. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass ENNReal Interval

noncomputable section
namespace FixedMass

theorem physicalScreeningOnSchedulePrefix_congr_index {Ω : Type*} [MeasurableSpace Ω]
    {N i j : ℕ} (m : ℝ) (hm : 0 < m) (U : ScreeningPotentialSection Ω) (q : Fin N → ScreeningRadius)
    (hi : i ≤ N) (hj : j ≤ N) (h : i=j) :
    physicalScreeningOnSchedulePrefix m hm U q hi = physicalScreeningOnSchedulePrefix m hm U q hj := by
  subst j
  rfl

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 3000 in
theorem eventually_physicalSmallThreshold_geometric_window_bounds_weak_cutoff
    {m δ α c A z₁ strength J H₀ B d a K : ℝ} (hm : 0 < m) (hδ : 0 < δ)
    (hα : 0 < α) (hα' : 2*α < 1) (hc : 0 < c) (hA : 1 ≤ A) (hz₁ : 0 < z₁)
    (hstrength : 0 < strength) (hJ : 0 < J) (hH₀ : 0 ≤ H₀) (hB : 16 ≤ B) (hd : 0 < d)
    (hK : 1 ≤ K) (ha : 1 < a) (ha' : Real.log a ≤ Real.log (4/3)) {k₀ : ℕ} (hk₀ : 1 ≤ k₀)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) :
    ∃ C D Btail Bmean : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ 0 < Btail ∧ 0 ≤ Bmean ∧ ∀ᶠ L : ℝ in atTop,
      ∀ {N : ℕ} (q : Fin N → ScreeningRadius)
      {r₀ ε T z Bclamp : ℝ} (hr₀ : 0 < r₀) (hε : 0 < ε) (hBclamp : 0 ≤ Bclamp)
      (counterterm : ℝ), 0 < z → z ≤ 1 → roughThreshold strength L k₀ ≤ z → K*roughThreshold strength L k₀ ≤ z₁ →
      let t (j : ℕ) := (j:ℝ)*Real.log a
      let e (j : ℕ) := if j=N then T else t (j+1)
      let r (v : ℝ) := r₀*Real.exp v
      let hr (v : ℝ) := mul_pos hr₀ (Real.exp_pos v)
      let R := r T
      let hR := hr T
      ∀ [Fact (0 < (1:ℝ)/R)],
      let hθ : 0 < α*R^2 := mul_pos hα (sq_pos_of_pos hR)
      let U := clampedScreeningInitial hBclamp strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let μ := physicalScreeningProductLaw P L q
      let start := max 0 (T-20*Real.log L)
      let mid := max 0 (physicalNonlinearPointSplitTime T)
      let ℓ := screeningClockPrefixIndex t N start
      let j := screeningClockPrefixIndex t N mid
      let hℓ := screeningClockPrefixIndex_le t N start
      let hj := screeningClockPrefixIndex_le t N mid
      (t N ≤ T) → (T ≤ t (N+1)) → 0 ≤ physicalNonlinearPointSplitTime T →
      R ≤ 1/2 → 2*Real.pi*R ≤ 1 → 4*(α*R^2) ≤ 1 → 2*Real.sqrt α ≤ 1/R →
      (∀ j : Fin N, (q j).radius = screeningRadius r₀ a (j.val+1) ∧
        (q j).width = B*(q j).radius ∧ (q j).width ≤ 8 ∧ 0 < (q j).delta) →
      (∀ (j : ℕ) (hj : j ≤ N), screeningScheduleInputReach (q ∘ Fin.castLE hj)+ε*φ.radius ≤ H₀*r (t j)) →
      (∀ (j : ℕ) (hj : j ≤ N), ∀ v ∈ Icc (t j) (e j), ∀ p,
        physicalScreeningGapAt m hm (hr v) δ
          ((physicalScreeningValidOnProduct hm U (q ∘ Fin.castLE hj)).operator p)) →
      (∀ (j : ℕ) (hj : j < N) (v w : ℝ), v ∈ Icc (t j) (t (j+1)) →
        w ∈ Icc (roughThreshold strength L k₀) z₁ →
        physicalOrdinaryRoughTail P L m hm hr₀ hα U (q ∘ Fin.castLE hj.le) v w ≤ A*Real.exp (-(c*L*w^2))) →
      (∀ (j : ℕ) (hj : j ≤ N) (v w : ℝ), v ∈ Icc (t j) (e j) →
        w ∈ Icc (K*roughThreshold strength L k₀) z₁ →
        physicalOrdinaryRoughTail P L m hm hr₀ hα U (q ∘ Fin.castLE hj) v w ≤ A*Real.exp (-(c*L*w^2))) →
      (∀ j : Fin N, let q₀ := q ∘ Fin.castLE (Nat.le_of_lt j.isLt);
        physicalScreeningProductLaw P L q₀ {p | screeningEnergy m hm (q j)
          (physicalScreeningOnProduct m hm U q₀) p 0 < 5*(q j).delta} ≤
        ENNReal.ofReal (Real.exp (-(d*L)))) →
      ∀ x y : UnitTorus,
      let η := r mid/R
      let M := (1+|Real.log (1:ℝ)|+20+|Real.log strength|+1/2)*(1+Real.log L)
      let X p := R^6*(physicalHeatSmoothedKernel hθ (ordinaryEffectivePath hm r₀
        (physicalScreeningOnSchedulePrefix m hm U q hℓ).operator start p) (x,y)).re
      let Y p := R^6*(physicalHeatSmoothedKernel hθ (ordinaryEffectivePath hm r₀
        (physicalScreeningOnSchedulePrefix m hm U q hj).operator mid p) (x,y)).re
      let Z p := R^6*(physicalHeatSmoothedKernel hθ
        (ordinaryEffectivePath hm r₀ (physicalScreeningOnProduct m hm U q).operator T p) (x,y)).re
      0 < η ∧ η ≤ 1 ∧ ((j-ℓ:ℕ):ℝ)+1 ≤ (2+(|Real.log (1:ℝ)|+20)/Real.log a)*(1+Real.log L) ∧
      (μ.real {p | 2*C*((((j-ℓ:ℕ):ℝ)+1)*M^4*(z/Real.sqrt L)*(1+Real.log L)^(2*k₀) +
        (D+48*Real.exp 1)*z^2*η^2*(1+|Real.log η|+|Real.log z|)^4)
        < |centeredKernelStatistic μ Y p-centeredKernelStatistic μ X p|} ≤
          (((j-ℓ:ℕ):ℝ)+1)*(8*Real.exp (-(J*L*z^2)))) ∧
      (μ.real {p | Btail*z^2 < |centeredKernelStatistic μ Z p-centeredKernelStatistic μ Y p|} ≤
        (2+|Real.log (1/2)|/Real.log a)*(2*Real.exp (-(J*L*z^2)))) ∧
      |(∫ p,Z p ∂μ)-(∫ p,Y p ∂μ)| ≤ Bmean*((roughThreshold strength L k₀)^2+L⁻¹) := by
  have ha₁ : Real.log a ≤ 1 := ha'.trans (by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4/3)
    linarith only [h])
  obtain ⟨C,hC,D,hD,hEarly⟩ := eventually_physicalEarlyGeometricPoint_bounds hm hδ hα hα' hc hA hz₁
    hstrength (c₀ := 1) zero_lt_one hJ hH₀ hB hd ha ha' hk₀ φ W
  obtain ⟨Btail,Bmean,hBtail,hBmean,hLate⟩ := exists_physicalLateGeometricPoint_bounds_at_index
    hm hδ hα hα' hc hA hz₁ hB hd hJ ha ha₁
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hK₂ : 0 < K^2 := sq_pos_of_pos (zero_lt_one.trans_le hK)
  refine ⟨C,D,Btail*K^2,Bmean*K^2,hC,hD,mul_pos hBtail hK₂,mul_nonneg hBmean hK₂.le,?_⟩
  filter_upwards [hEarly,eventually_roughThreshold_large_deviation_scale hstrength hk₀,
    eventually_ge_atTop (2:ℝ)] with L hEarly hDev hL
  intro N q r₀ ε T z Bclamp hr₀ hε hBclamp counterterm hz hzOne hzLower hz₁Lower
    t e r hr R hR _ hθ U μ start mid ℓ j hℓ hj hT₀ hT₁ hSplit hRhalf hRπ hRtime hPer
    hStageGeo hReach hGap hStrong hRough hRare x y η M X Y Z
  obtain ⟨hs₀,hsm,hmT,hℓj,hjN,hsWin,hmWin,hLower,_,_,_⟩ := physicalSmallThresholdClocks_bounds
    ha hL hr₀ hT₀ hT₁
  have hMid : mid = physicalNonlinearPointSplitTime T := max_eq_right hSplit
  have hjlt : j < N := (physicalSmallThreshold_midpoint_idx_lt ha ha' hL hr₀ hT₀ hT₁ hSplit).2
  have hz₀ : 0 ≤ roughThreshold strength L k₀ := by
    unfold roughThreshold
    exact mul_nonneg (mul_nonneg hstrength.le (Real.rpow_nonneg (by linarith only [hL]) _))
      (pow_nonneg (add_nonneg zero_le_one (Real.log_nonneg ((by norm_num : (1:ℝ) ≤ 2).trans hL))) _)
  have hz₁Lower' : roughThreshold strength L k₀ ≤ z₁ :=
    (le_mul_of_one_le_left hz₀ hK).trans hz₁Lower
  let nEarly := j-ℓ
  have hEq : ℓ+nEarly=j := Nat.add_sub_of_le hℓj
  have hdN : ℓ+nEarly ≤ N := hEq.le.trans hj
  let q' := q ∘ Fin.castLE hdN
  have hPrefix (k : ℕ) (hk : k ≤ ℓ+nEarly) : q' ∘ Fin.castLE hk = q ∘ Fin.castLE (hk.trans hdN) :=
    funext fun _ ↦ congrArg q (Fin.ext rfl)
  let e' (k : ℕ) := if k=ℓ+nEarly then mid else t (k+1)
  have hClock (k : ℕ) (hk : k ≤ ℓ+nEarly) : e' k ≤ e k := by
    by_cases h : k=N
    · have h' : k=ℓ+nEarly := le_antisymm hk (h ▸ hdN)
      rw [show e' k = mid from if_pos h',show e k = T from if_pos h]
      exact hmT
    · rw [show e k = t (k+1) from if_neg h]
      by_cases h' : k=ℓ+nEarly
      · rw [show e' k = mid from if_pos h',h',hEq]
        exact hmWin.2
      · rw [show e' k = t (k+1) from if_neg h']
  have hGap' (k : ℕ) (hk : k ≤ ℓ+nEarly) (v : ℝ) (hv : v ∈ Icc (t k) (e' k)) (ω) :
      physicalScreeningGapAt m hm (hr v) δ
        ((physicalScreeningValidOnProduct hm U (q' ∘ Fin.castLE hk)).operator ω) := by
    rw [hPrefix k hk]
    exact hGap k (hk.trans hdN) v ⟨hv.1,hv.2.trans (hClock k hk)⟩ ω
  have hRough' (k : ℕ) (hk : k ≤ ℓ+nEarly) (v w : ℝ) (hv : v ∈ Icc (t k) (e' k))
      (hw : w ∈ Icc (roughThreshold strength L k₀) z₁) :
      physicalOrdinaryRoughTail P L m hm hr₀ hα U (q' ∘ Fin.castLE hk) v w ≤ A*Real.exp (-(c*L*w^2)) := by
    rw [hPrefix k hk]
    have hkN : k < N := hk.trans_lt (hEq.le.trans_lt hjlt)
    exact hStrong k hkN v w ⟨hv.1,(hv.2.trans (hClock k hk)).trans_eq (if_neg hkN.ne)⟩ hw
  have hRare' (k : Fin (ℓ+nEarly)) :
      let q₀ := q' ∘ Fin.castLE (Nat.le_of_lt k.isLt)
      physicalScreeningProductLaw P L q₀ {p | screeningEnergy m hm (q' k)
        (physicalScreeningOnProduct m hm U q₀) p 0 < 5*(q' k).delta} ≤ ENNReal.ofReal (Real.exp (-(d*L))) := by
    intro q₀
    change physicalScreeningProductLaw P L (q' ∘ Fin.castLE (Nat.le_of_lt k.isLt))
      {p | screeningEnergy m hm (q' k) (physicalScreeningOnProduct m hm U (q' ∘ Fin.castLE (Nat.le_of_lt k.isLt)))
        p 0 < 5*(q' k).delta} ≤ _
    rw [hPrefix _ _]
    exact hRare (Fin.castLE hdN k)
  have hEarly' := hEarly hdN q hr₀ hε hBclamp counterterm hz hzOne hzLower hz₁Lower' hsWin.1 hsWin.2 hsm hMid.le
    (by simpa only [hEq] using hmWin.1) (by simpa only [hEq] using hmWin.2) hRhalf hRπ hRtime hPer
    (by simpa only [one_mul] using hLower) (fun k ↦ (hStageGeo k).1)
    (fun k ↦ (hStageGeo (Fin.castLE hdN k)).2)
    (fun k hk ↦ by rw [hPrefix k hk]; exact hReach k (hk.trans hdN)) hGap' hRough' hRare' x y
  have hPstart := physicalScreeningOnSchedulePrefix_congr_index m hm U q ((Nat.le_add_right ℓ nEarly).trans hdN) hℓ rfl
  have hPmid := physicalScreeningOnSchedulePrefix_congr_index m hm U q hdN hj hEq
  let point (v : ℝ) (S : ScreeningPotentialSection (Ω × (Fin N → UnitTorusCandidate)))
      (p : Ω × (Fin N → UnitTorusCandidate)) :=
    R^6*(physicalHeatSmoothedKernel hθ (ordinaryEffectivePath hm r₀ S.operator v p) (x,y)).re
  have hX : point start (physicalScreeningOnSchedulePrefix m hm U q ((Nat.le_add_right ℓ nEarly).trans hdN)) = X :=
    congrArg (point start) hPstart
  have hY : point mid (physicalScreeningOnSchedulePrefix m hm U q hdN) = Y := congrArg (point mid) hPmid
  have hL₀ : 0 ≤ L := (by norm_num : (0:ℝ) ≤ 2).trans hL
  have hDev' : 1 ≤ L*(K*z)^2 := (hDev hzLower).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hz.le (le_mul_of_one_le_left hz.le hK) 2) hL₀)
  have hD₀ : 0 ≤ 2+|Real.log (1/2)|/Real.log a := add_nonneg (by norm_num)
    (div_nonneg (abs_nonneg _) (Real.log_pos ha).le)
  have hLate' := hLate φ W hj q hr₀ hBclamp hε strength counterterm
    ((by norm_num : (1:ℝ) ≤ 2).trans hL) (mul_nonneg hK₀ hz₀) hz₁Lower
    (mul_pos (zero_lt_one.trans_le hK) hz) (mul_le_mul_of_nonneg_left hzLower hK₀) hDev'
    hmWin.1 hmWin.2 ⟨hMid.ge,hmT⟩ hT₀ hT₁ hRhalf hRπ hRtime hStageGeo hGap hRough hRare x y
  have hrMono : Monotone r := fun _ _ hab ↦ mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hab) hr₀.le
  have hCount : (nEarly:ℝ)+1 ≤ (2+(|Real.log (1:ℝ)|+20)/Real.log a)*(1+Real.log L) := by
    have hEnd : screeningRadius r₀ a (ℓ+nEarly) ≤ R := by
      rw [← screeningRadius_log_time r₀ (zero_lt_one.trans ha)]
      exact hrMono ((by simpa only [hEq] using hmWin.1 : t (ℓ+nEarly) ≤ mid).trans hmT)
    have hRatio (i : Fin nEarly) : (1:ℝ)*L^(-(20:ℝ)) ≤ screeningRadius r₀ a (ℓ+i.val+1)/R := by
      rw [one_mul,← screeningRadius_log_time r₀ (zero_lt_one.trans ha)]
      refine hLower.trans (div_le_div_of_nonneg_right (hrMono (hsWin.2.trans ?_)) hR.le)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show ℓ+1 ≤ ℓ+i.val+1 by omega)) (Real.log_pos ha).le
    exact physicalNonlinearClockWindow_geometric_count ha hr₀ hR zero_lt_one (by linarith only [hL]) hEnd hRatio
  refine ⟨div_pos (hr mid) hR,(div_le_one hR).2 (hrMono hmT),hCount,?_,?_,?_⟩
  · rw [← hY,← hX]
    exact hEarly'
  · exact measureReal_late_point_tail_of_weak_cutoff hD₀ hJ.le hL₀ hK hz.le hLate'.1
  · exact abs_late_mean_of_weak_cutoff hBmean hK hL₀ hLate'.2

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 3000 in
theorem eventually_physicalSmallThreshold_geometric_window_bounds
    {m δ α c A z₁ strength J H₀ B d a : ℝ} (hm : 0 < m) (hδ : 0 < δ)
    (hα : 0 < α) (hα' : 2*α < 1) (hc : 0 < c) (hA : 1 ≤ A) (hz₁ : 0 < z₁)
    (hstrength : 0 < strength) (hJ : 0 < J) (hH₀ : 0 ≤ H₀) (hB : 16 ≤ B) (hd : 0 < d)
    (ha : 1 < a) (ha' : Real.log a ≤ Real.log (4/3)) {k₀ : ℕ} (hk₀ : 1 ≤ k₀)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) :
    ∃ C D Btail Bmean : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ 0 < Btail ∧ 0 ≤ Bmean ∧ ∀ᶠ L : ℝ in atTop,
      ∀ {N : ℕ} (q : Fin N → ScreeningRadius)
      {r₀ ε T z Bclamp : ℝ} (hr₀ : 0 < r₀) (hε : 0 < ε) (hBclamp : 0 ≤ Bclamp)
      (counterterm : ℝ), 0 < z → z ≤ 1 → roughThreshold strength L k₀ ≤ z → roughThreshold strength L k₀ ≤ z₁ →
      let t (j : ℕ) := (j:ℝ)*Real.log a
      let e (j : ℕ) := if j=N then T else t (j+1)
      let r (v : ℝ) := r₀*Real.exp v
      let hr (v : ℝ) := mul_pos hr₀ (Real.exp_pos v)
      let R := r T
      let hR := hr T
      ∀ [Fact (0 < (1:ℝ)/R)],
      let hθ : 0 < α*R^2 := mul_pos hα (sq_pos_of_pos hR)
      let U := clampedScreeningInitial hBclamp strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let μ := physicalScreeningProductLaw P L q
      let start := max 0 (T-20*Real.log L)
      let mid := max 0 (physicalNonlinearPointSplitTime T)
      let ℓ := screeningClockPrefixIndex t N start
      let j := screeningClockPrefixIndex t N mid
      let hℓ := screeningClockPrefixIndex_le t N start
      let hj := screeningClockPrefixIndex_le t N mid
      (t N ≤ T) → (T ≤ t (N+1)) → 0 ≤ physicalNonlinearPointSplitTime T →
      R ≤ 1/2 → 2*Real.pi*R ≤ 1 → 4*(α*R^2) ≤ 1 → 2*Real.sqrt α ≤ 1/R →
      (∀ j : Fin N, (q j).radius = screeningRadius r₀ a (j.val+1) ∧
        (q j).width = B*(q j).radius ∧ (q j).width ≤ 8 ∧ 0 < (q j).delta) →
      (∀ (j : ℕ) (hj : j ≤ N), screeningScheduleInputReach (q ∘ Fin.castLE hj)+ε*φ.radius ≤ H₀*r (t j)) →
      (∀ (j : ℕ) (hj : j ≤ N), ∀ v ∈ Icc (t j) (e j), ∀ p,
        physicalScreeningGapAt m hm (hr v) δ
          ((physicalScreeningValidOnProduct hm U (q ∘ Fin.castLE hj)).operator p)) →
      (∀ (j : ℕ) (hj : j ≤ N) (v w : ℝ), v ∈ Icc (t j) (e j) →
        w ∈ Icc (roughThreshold strength L k₀) z₁ →
        physicalOrdinaryRoughTail P L m hm hr₀ hα U (q ∘ Fin.castLE hj) v w ≤ A*Real.exp (-(c*L*w^2))) →
      (∀ j : Fin N, let q₀ := q ∘ Fin.castLE (Nat.le_of_lt j.isLt);
        physicalScreeningProductLaw P L q₀ {p | screeningEnergy m hm (q j)
          (physicalScreeningOnProduct m hm U q₀) p 0 < 5*(q j).delta} ≤
        ENNReal.ofReal (Real.exp (-(d*L)))) →
      ∀ x y : UnitTorus,
      let η := r mid/R
      let M := (1+|Real.log (1:ℝ)|+20+|Real.log strength|+1/2)*(1+Real.log L)
      let X p := R^6*(physicalHeatSmoothedKernel hθ (ordinaryEffectivePath hm r₀
        (physicalScreeningOnSchedulePrefix m hm U q hℓ).operator start p) (x,y)).re
      let Y p := R^6*(physicalHeatSmoothedKernel hθ (ordinaryEffectivePath hm r₀
        (physicalScreeningOnSchedulePrefix m hm U q hj).operator mid p) (x,y)).re
      let Z p := R^6*(physicalHeatSmoothedKernel hθ
        (ordinaryEffectivePath hm r₀ (physicalScreeningOnProduct m hm U q).operator T p) (x,y)).re
      0 < η ∧ η ≤ 1 ∧ ((j-ℓ:ℕ):ℝ)+1 ≤ (2+(|Real.log (1:ℝ)|+20)/Real.log a)*(1+Real.log L) ∧
      (μ.real {p | 2*C*((((j-ℓ:ℕ):ℝ)+1)*M^4*(z/Real.sqrt L)*(1+Real.log L)^(2*k₀) +
        (D+48*Real.exp 1)*z^2*η^2*(1+|Real.log η|+|Real.log z|)^4)
        < |centeredKernelStatistic μ Y p-centeredKernelStatistic μ X p|} ≤
          (((j-ℓ:ℕ):ℝ)+1)*(8*Real.exp (-(J*L*z^2)))) ∧
      (μ.real {p | Btail*z^2 < |centeredKernelStatistic μ Z p-centeredKernelStatistic μ Y p|} ≤
        (2+|Real.log (1/2)|/Real.log a)*(2*Real.exp (-(J*L*z^2)))) ∧
      |(∫ p,Z p ∂μ)-(∫ p,Y p ∂μ)| ≤ Bmean*((roughThreshold strength L k₀)^2+L⁻¹) := by
  obtain ⟨C,D,Btail,Bmean,hC,hD,hBtail,hBmean,h⟩ := eventually_physicalSmallThreshold_geometric_window_bounds_weak_cutoff
    hm hδ hα hα' hc hA hz₁ hstrength hJ hH₀ hB hd (K := 1) le_rfl ha ha' hk₀ φ W
  refine ⟨C,D,Btail,Bmean,hC,hD,hBtail,hBmean,?_⟩
  filter_upwards [h] with L h
  intro N q r₀ ε T z Bclamp hr₀ hε hBclamp counterterm hz hzOne hzLower hz₁Lower
    t e r hr R hR _ hθ U μ start mid ℓ j hℓ hj hT₀ hT₁ hSplit hRhalf hRπ hRtime hPer
    hStageGeo hReach hGap hRough hRare x y
  exact h q hr₀ hε hBclamp counterterm hz hzOne hzLower (by simpa only [one_mul] using hz₁Lower)
    hT₀ hT₁ hSplit hRhalf hRπ hRtime hPer hStageGeo hReach hGap
    (fun p hp v w hv hw ↦ hRough p hp.le v w ⟨hv.1,hv.2.trans_eq (if_neg hp.ne).symm⟩ hw)
    (fun p hp v w hv hw ↦ hRough p hp v w hv (by simpa only [one_mul] using hw)) hRare x y

end FixedMass
