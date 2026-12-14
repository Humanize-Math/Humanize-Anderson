import FixedMass.PhysicalNonlinearClockWindow
import FixedMass.PhysicalNonlinearLatePointTail
import FixedMass.PhysicalLatePointMean
import FixedMass.PhysicalLateStagePrefixBounds
import FixedMass.PhysicalNonlinearPathGap
import FixedMass.PhysicalTerminalScheduleGap

/-! The late point estimates on the actual geometric configuration.
The interval and jump hypotheses are read from the reached prefixes
of the same physical sample. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass ENNReal Interval

noncomputable section
namespace FixedMass

set_option maxHeartbeats 5700000 in
set_option maxRecDepth 3000 in
theorem exists_physicalLateGeometricPoint_bounds
    {m δ α c A z₁ B d J a : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hα' : 2*α < 1)
    (hc : 0 < c) (hA : 1 ≤ A) (hz₁ : 0 < z₁) (hB : 16 ≤ B) (hd : 0 < d) (hJ : 0 < J)
    (ha : 1 < a) (ha' : Real.log a ≤ 1) :
    ∃ Btail Bmean : ℝ, 0 < Btail ∧ 0 ≤ Bmean ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {ℓ n : ℕ} (q : Fin (ℓ+n) → ScreeningRadius)
      {L r₀ start T z₀ z Bclamp ε : ℝ} (hr₀ : 0 < r₀) (hBclamp : 0 ≤ Bclamp) (hε : 0 < ε)
      (strength counterterm : ℝ), 1 ≤ L → 0 ≤ z₀ → z₀ ≤ z₁ → 0 < z → z₀ ≤ z → 1 ≤ L*z^2 →
      let t (j : ℕ) := (j:ℝ)*Real.log a
      let e (j : ℕ) := if j=ℓ+n then T else t (j+1)
      let r (v : ℝ) := r₀*Real.exp v
      let hr (v : ℝ) := mul_pos hr₀ (Real.exp_pos v)
      let R := r T
      let hθ : 0 < α*R^2 := mul_pos hα (sq_pos_of_pos (hr T))
      let U := clampedScreeningInitial hBclamp strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let μ := physicalScreeningProductLaw P L q
      (t ℓ ≤ start) → (start ≤ t (ℓ+1)) → start ∈ Icc (physicalNonlinearPointSplitTime T) T →
      (t (ℓ+n) ≤ T) → (T ≤ t (ℓ+n+1)) → R ≤ 1/2 → 2*Real.pi*R ≤ 1 → 4*(α*R^2) ≤ 1 →
      (∀ j : Fin (ℓ+n), (q j).radius = screeningRadius r₀ a (j.val+1) ∧
        (q j).width = B*(q j).radius ∧ (q j).width ≤ 8 ∧ 0 < (q j).delta) →
      (∀ (j : ℕ) (hj : j ≤ ℓ+n), ∀ v ∈ Icc (t j) (e j), ∀ p,
        physicalScreeningGapAt m hm (hr v) δ
          ((physicalScreeningValidOnProduct hm U (q ∘ Fin.castLE hj)).operator p)) →
      (∀ (j : ℕ) (hj : j ≤ ℓ+n) (v w : ℝ), v ∈ Icc (t j) (e j) → w ∈ Icc z₀ z₁ →
        physicalOrdinaryRoughTail P L m hm hr₀ hα U (q ∘ Fin.castLE hj) v w ≤ A*Real.exp (-(c*L*w^2))) →
      (∀ j : Fin (ℓ+n), let q₀ := q ∘ Fin.castLE (Nat.le_of_lt j.isLt);
        physicalScreeningProductLaw P L q₀ {p | screeningEnergy m hm (q j)
          (physicalScreeningOnProduct m hm U q₀) p 0 < 5*(q j).delta} ≤
        ENNReal.ofReal (Real.exp (-(d*L)))) →
      ∀ x y : UnitTorus,
      let X p := R^6*(physicalHeatSmoothedKernel hθ (ordinaryEffectivePath hm r₀
        (physicalScreeningOnSchedulePrefix m hm U q (Nat.le_add_right ℓ n)).operator start p) (x,y)).re
      let Y p := R^6*(physicalHeatSmoothedKernel hθ
        (ordinaryEffectivePath hm r₀ (physicalScreeningOnProduct m hm U q).operator T p) (x,y)).re
      (μ.real {p | Btail*z^2 < |centeredKernelStatistic μ Y p-centeredKernelStatistic μ X p|} ≤
        (2+|Real.log (1/2)|/Real.log a)*(2*Real.exp (-(J*L*z^2)))) ∧
      |(∫ p,Y p ∂μ)-(∫ p,X p ∂μ)| ≤ Bmean*(z₀^2+L⁻¹) := by
  obtain ⟨Ct,hCt,hTail⟩ := exists_measure_physicalNonlinearLatePointSuffix_le hm hδ hα hα' hc hA hz₁ hB hd hJ
  obtain ⟨Cm,hCm,hMean⟩ := exists_abs_physicalNonlinearLatePoint_mean_le hm hδ hα hα' hc hA hz₁ hB hd
  let D := 2+|Real.log (1/2)|/Real.log a
  have hD₀ : 0 ≤ |Real.log (1/2)|/Real.log a := div_nonneg (abs_nonneg _) (Real.log_pos ha).le
  have hD : 0 < D := add_pos_of_pos_of_nonneg (by norm_num) hD₀
  refine ⟨D*Ct,D*Cm,mul_pos hD hCt,mul_nonneg hD.le hCm,?_⟩
  intro Ω _ P _ φ W ℓ n q L r₀ start T z₀ z Bclamp ε hr₀ hBclamp hε strength counterterm
    hL hz0 hz1 hz hzz hLz t e r hr R hθ U μ hStart₀ hStart₁ hStart hStop₀ hStop₁ hRhalf hRπ hRtime
    hStageGeo hGap hRough hRare x y X Y
  obtain ⟨a₀,b₀,ha₀,hb₀,hMon,hMeet,hLen,hWindow,hCut⟩ := exists_physicalNonlinear_clockWindow
    ha hStart₀ hStart₁ hStart.2 hStop₀ hStop₁
  have ht : Monotone t := fun _ _ h ↦ mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (Real.log_pos ha).le
  have hrMono : Monotone r := fun _ _ h ↦ mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h) hr₀.le
  have hCutStrict : StrictMono (cutoffTime r₀) := by
    intro p q hp
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hp (by norm_num))) (sq_pos_of_pos hr₀)
  have hAclock (j : Fin n) : a₀ j.succ = t (ℓ+j.val+1) := by
    apply hCutStrict.injective
    refine (hCut r₀ j).trans ?_
    change screeningRadius r₀ a (ℓ+j.val+1)^2 = cutoffTime r₀ (((ℓ+j.val+1:ℕ):ℝ)*Real.log a)
    rw [cutoffTime_eq_logRadius_sq,screeningRadius_log_time r₀ (zero_lt_one.trans ha)]
  have hAleft (i : Fin (n+1)) : t (ℓ+i.val) ≤ a₀ i := by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simpa only [ha₀,Fin.val_zero,Nat.add_zero] using hStart₀
    · rw [hAclock,Fin.val_succ,Nat.add_assoc]
  have hBright (i : Fin (n+1)) : b₀ i = e (ℓ+i.val) := by
    by_cases h : i.val<n
    · let j : Fin n := ⟨i.val,h⟩
      have hi : i=j.castSucc := Fin.ext rfl
      rw [hi,hMeet,hAclock]
      exact (if_neg (by have := j.isLt; omega : ℓ+j.val ≠ ℓ+n)).symm
    · have hi : i=Fin.last n := Fin.ext (by rw [Fin.val_last]; have := i.isLt; omega)
      rw [hi,hb₀]
      exact (if_pos (show ℓ+(Fin.last n).val=ℓ+n from by rw [Fin.val_last])).symm
  let V := physicalScreeningSuffixSection m hm U q
  have hBothGap (i : Fin (n+1)) : ∀ᵐ ω ∂μ, ∀ v ∈ Icc (a₀ i) (b₀ i),
      physicalScreeningGapAt m hm (hr v) δ ((V i).operator ω) := by
    let hj : ℓ+i.val ≤ ℓ+n := by have := i.isLt; omega
    apply ae_physicalScreeningOnSchedulePrefix_gapOn_of_valid hm L U q hj r hr _
    intro p v hv
    exact hGap (ℓ+i.val) hj v ⟨(hAleft i).trans hv.1,hv.2.trans_eq (hBright i)⟩ p
  have hAtStart (i : Fin (n+1)) : ∀ᵐ ω ∂μ, physicalScreeningGapAt m hm (hr (a₀ i)) δ ((V i).operator ω) :=
    (hBothGap i).mono fun _ h ↦ h (a₀ i) ⟨le_rfl,(hLen i).1⟩
  have hShape (i : Fin (n+1)) (v : ℝ) (hv : v ∈ Ioc (a₀ i) (b₀ i)) :
      R/2 ≤ r v ∧ r v ≤ 1/2 ∧ 2*Real.pi*r v ≤ 1 ∧ 4*(α*(r v)^2) ≤ 1 ∧ α*(r v)^2 ≤ α*R^2 := by
    have hvlate : v ∈ Icc (physicalNonlinearPointSplitTime T) T :=
      ⟨hStart.1.trans ((hWindow i).1.1.trans hv.1.le),hv.2.trans (hWindow i).2.2⟩
    obtain ⟨hvr₀,hvr₁⟩ := physicalNonlinearPoint_late_radius hr₀ hvlate
    have hvSq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hr v).le hvr₁ 2) hα.le
    exact ⟨hvr₀,hvr₁.trans hRhalf,(mul_le_mul_of_nonneg_left hvr₁ (by positivity)).trans hRπ,
      (mul_le_mul_of_nonneg_left hvSq (by norm_num)).trans hRtime,hvSq⟩
  have hRough' (i : Fin (n+1)) (v : ℝ) (hv : v ∈ Ioc (a₀ i) (b₀ i)) (x : UnitTorus)
      (w : ℝ) (hw : w ∈ Icc z₀ z₁) : μ
        (physicalRoughKernelGood (mul_pos hα (sq_pos_of_pos (hr v))) (r v) w
          (ordinaryEffectivePath hm r₀ (V i).operator v) x)ᶜ ≤ ENNReal.ofReal (A*Real.exp (-(c*L*w^2))) := by
    let hj : ℓ+i.val ≤ ℓ+n := by have := i.isLt; omega
    have h := measure_physicalRoughKernelBad_onSchedulePrefix_eq_origin φ W hm hr₀ hα hBclamp hε
      strength counterterm L q hj v w x
    exact h.trans_le (ENNReal.ofReal_le_ofReal
      (hRough _ hj v w ⟨(hAleft i).trans hv.1.le,hv.2.trans_eq (hBright i)⟩ hw))
  have hCutt (i : Fin n) : cutoffTime r₀ (a₀ i.succ) = (q (Fin.natAdd ℓ i)).radius^2 := by
    rw [(hStageGeo (Fin.natAdd ℓ i)).1]
    exact hCut r₀ i
  have hStage (i : Fin n) :
      let q' := physicalStagePrefix q (Fin.natAdd ℓ i)
      let j := q' (Fin.last (Fin.natAdd ℓ i).val)
      let ρ := j.radius
      let ν := physicalScreeningProductLaw P L q'
      let U₀ := physicalScreeningPrefixSection m hm U q'
      let U₁ := physicalScreeningOnProduct m hm U q'
      j.width = B*ρ ∧ j.width ≤ 8 ∧ 0 < j.delta ∧
      R/2 ≤ ρ ∧ ρ ≤ 1/2 ∧ 2*Real.pi*ρ ≤ 1 ∧ 4*(α*ρ^2) ≤ 1 ∧ α*ρ^2 ≤ α*R^2 ∧
      (∀ x, physicalScreeningProductLaw P L (q' ∘ Fin.castSucc)
        {ω | screeningEnergy m hm j (physicalScreeningOnProduct m hm U (q' ∘ Fin.castSucc)) ω x <
          5*j.delta} ≤ ENNReal.ofReal (Real.exp (-(d*L)))) ∧
      (∀ᵐ ω ∂ν, physicalScreeningGapAt m hm j.radius_pos δ (U₀.operator ω)) ∧
      (∀ᵐ ω ∂ν, physicalScreeningGapAt m hm j.radius_pos δ (U₁.operator ω)) := by
    intro q' j ρ ν U₀ U₁
    let k := Fin.natAdd ℓ i
    have hJ : j = q k := congrArg q (Fin.ext rfl)
    obtain ⟨hρ,hWidth,hSmall,hDelta⟩ := hStageGeo k
    have hZ : ρ = r (a₀ i.succ) := by
      change j.radius = _
      rw [hJ,hρ,hAclock]
      exact (screeningRadius_log_time r₀ (zero_lt_one.trans ha) _).symm
    have hP : a₀ i.succ ∈ Icc (physicalNonlinearPointSplitTime T) T :=
      ⟨hStart.1.trans (hWindow i.succ).1.1,(hWindow i.succ).1.2⟩
    obtain ⟨hR₀,hR₁⟩ := physicalNonlinearPoint_late_radius hr₀ hP
    have hSq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hr (a₀ i.succ)).le hR₁ 2) hα.le
    have hPreEq : q' ∘ Fin.castSucc = q ∘ Fin.castLE (Nat.le_of_lt k.isLt) := funext fun _ ↦ congrArg q (Fin.ext rfl)
    have hRare' : physicalScreeningProductLaw P L (q' ∘ Fin.castSucc)
        {p | screeningEnergy m hm j (physicalScreeningOnProduct m hm U (q' ∘ Fin.castSucc)) p 0 < 5*j.delta} ≤
          ENNReal.ofReal (Real.exp (-(d*L))) := by simpa only [hPreEq,hJ] using hRare k
    have hAt : a₀ i.succ = t (k.val+1) := hAclock i
    have hPreTime : a₀ i.succ ∈ Icc (t k.val) (e k.val) := by
      rw [hAt]
      exact ⟨ht (Nat.le_succ _),(if_neg k.isLt.ne).ge⟩
    have hPostTime : a₀ i.succ ∈ Icc (t (k.val+1)) (e (k.val+1)) := by
      refine ⟨hAt.ge,?_⟩
      by_cases h : k.val+1=ℓ+n
      · exact hP.2.trans_eq (if_pos h).symm
      · exact hAt.le.trans ((ht (Nat.le_succ _)).trans_eq (if_neg h).symm)
    have hPre := hGap k.val k.isLt.le (a₀ i.succ) hPreTime
    have hPost := hGap (k.val+1) k.isLt (a₀ i.succ) hPostTime
    have hValidPre (p) : physicalScreeningGapAt m hm j.radius_pos δ
        ((physicalScreeningValidOnProduct hm U (q' ∘ Fin.castSucc)).operator p) := by
      rw [hPreEq]
      exact (physicalScreeningGapAt_congr_radius hm hZ _).2 (hPre p)
    have hValidPost (p) : physicalScreeningGapAt m hm j.radius_pos δ ((physicalScreeningValidOnProduct hm U q').operator p) :=
      (physicalScreeningGapAt_congr_radius hm hZ _).2 (hPost p)
    have hProb := physicalOrdinaryLastJump_probabilistic_bounds_of_valid φ W hm hBclamp hε
      strength counterterm L q' _ hRare' hValidPre hValidPost
    refine ⟨?_,(by simpa only [hJ] using hSmall),(by simpa only [hJ] using hDelta),?_,?_,?_,?_,?_,hProb⟩
    · change j.width = B*j.radius
      rwa [hJ]
    · exact hR₀.trans_eq hZ.symm
    · exact hZ.le.trans (hR₁.trans hRhalf)
    · rw [hZ]
      exact (mul_le_mul_of_nonneg_left hR₁ (by positivity)).trans hRπ
    · rw [hZ]
      exact (mul_le_mul_of_nonneg_left hSq (by norm_num)).trans hRtime
    · rw [hZ]
      exact hSq
  have hLast (p : Ω × (Fin (ℓ+n) → UnitTorusCandidate)) : (V (Fin.last n)).operator p =
      (physicalScreeningOnProduct m hm U q).operator p := by
    change (physicalScreeningOnSchedulePrefix m hm U q _).operator p = _
    rw [physicalScreeningOnSchedulePrefix_operator]
    exact physicalScreeningPrefixOperator_all m hm U q p
  have hLastOp : (physicalScreeningSuffixSection m hm U q (Fin.last n)).operator =
      (physicalScreeningOnProduct m hm U q).operator := funext hLast
  have hFirstOp : (physicalScreeningSuffixSection m hm U q 0).operator =
      (physicalScreeningOnSchedulePrefix m hm U q (Nat.le_add_right ℓ n)).operator := rfl
  have hLen₁ (i : Fin (n+1)) : a₀ i ≤ b₀ i ∧ b₀ i-a₀ i ≤ 1 := ⟨(hLen i).1,(hLen i).2.trans ha'⟩
  have hCount : (n:ℝ)+1 ≤ D := by
    have hFinal : screeningRadius r₀ a (ℓ+n) ≤ R := by
      rw [← screeningRadius_log_time r₀ (zero_lt_one.trans ha)]
      exact hrMono hStop₀
    have hScale (i : Fin n) : R/2 ≤ screeningRadius r₀ a (ℓ+i.val+1) := by
      refine (physicalNonlinearPoint_late_radius hr₀
        ⟨hStart.1.trans (hWindow i.succ).1.1,(hWindow i.succ).1.2⟩).1.trans_eq ?_
      rw [hAclock]
      exact screeningRadius_log_time r₀ (zero_lt_one.trans ha) _
    exact physicalNonlinearClockWindow_comparable_count ha hr₀ (hr T) hFinal hScale
  have hTail' := hTail P U q hL hz0 hz1 hz hzz hLz hr₀ hθ (hr T) a₀ b₀ hMon hMeet hLen₁ hCutt hAtStart
    hBothGap hShape hRough' hStage x y
  have hMean' := hMean P U q hL hz0 hz1 hr₀ hθ (hr T) a₀ b₀ hMon hMeet hLen₁ hCutt hAtStart
    hBothGap hShape hRough' hStage x y
  simp only [ha₀,hb₀,hLastOp,hFirstOp] at hTail' hMean'
  have hCtail : ((n:ℝ)+1)*Ct*z^2 ≤ D*Ct*z^2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCount hCt.le) (sq_nonneg _)
  have hCmean : ((n:ℝ)+1)*Cm*(z₀^2+L⁻¹) ≤ D*Cm*(z₀^2+L⁻¹) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCount hCm) (by positivity)
  refine ⟨?_,hMean'.trans hCmean⟩
  exact (measureReal_mono (fun p hp ↦ hCtail.trans_lt hp)).trans
    (hTail'.trans (mul_le_mul_of_nonneg_right hCount (by positivity)))

set_option maxHeartbeats 1300000 in
theorem exists_physicalLateGeometricPoint_bounds_at_index
    {m δ α c A z₁ B d J a : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hα' : 2*α < 1)
    (hc : 0 < c) (hA : 1 ≤ A) (hz₁ : 0 < z₁) (hB : 16 ≤ B) (hd : 0 < d) (hJ : 0 < J)
    (ha : 1 < a) (ha' : Real.log a ≤ 1) :
    ∃ Btail Bmean : ℝ, 0 < Btail ∧ 0 ≤ Bmean ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {N ℓ : ℕ} (hℓ : ℓ ≤ N) (q : Fin N → ScreeningRadius)
      {L r₀ start T z₀ z Bclamp ε : ℝ} (hr₀ : 0 < r₀) (hBclamp : 0 ≤ Bclamp) (hε : 0 < ε)
      (strength counterterm : ℝ), 1 ≤ L → 0 ≤ z₀ → z₀ ≤ z₁ → 0 < z → z₀ ≤ z → 1 ≤ L*z^2 →
      let t (j : ℕ) := (j:ℝ)*Real.log a
      let e (j : ℕ) := if j=N then T else t (j+1)
      let r (v : ℝ) := r₀*Real.exp v
      let hr (v : ℝ) := mul_pos hr₀ (Real.exp_pos v)
      let R := r T
      let hθ : 0 < α*R^2 := mul_pos hα (sq_pos_of_pos (hr T))
      let U := clampedScreeningInitial hBclamp strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let μ := physicalScreeningProductLaw P L q
      (t ℓ ≤ start) → (start ≤ t (ℓ+1)) → start ∈ Icc (physicalNonlinearPointSplitTime T) T →
      (t N ≤ T) → (T ≤ t (N+1)) → R ≤ 1/2 → 2*Real.pi*R ≤ 1 → 4*(α*R^2) ≤ 1 →
      (∀ j : Fin N, (q j).radius = screeningRadius r₀ a (j.val+1) ∧
        (q j).width = B*(q j).radius ∧ (q j).width ≤ 8 ∧ 0 < (q j).delta) →
      (∀ (j : ℕ) (hj : j ≤ N), ∀ v ∈ Icc (t j) (e j), ∀ p,
        physicalScreeningGapAt m hm (hr v) δ
          ((physicalScreeningValidOnProduct hm U (q ∘ Fin.castLE hj)).operator p)) →
      (∀ (j : ℕ) (hj : j ≤ N) (v w : ℝ), v ∈ Icc (t j) (e j) → w ∈ Icc z₀ z₁ →
        physicalOrdinaryRoughTail P L m hm hr₀ hα U (q ∘ Fin.castLE hj) v w ≤ A*Real.exp (-(c*L*w^2))) →
      (∀ j : Fin N, let q₀ := q ∘ Fin.castLE (Nat.le_of_lt j.isLt);
        physicalScreeningProductLaw P L q₀ {p | screeningEnergy m hm (q j)
          (physicalScreeningOnProduct m hm U q₀) p 0 < 5*(q j).delta} ≤
        ENNReal.ofReal (Real.exp (-(d*L)))) →
      ∀ x y : UnitTorus,
      let X p := R^6*(physicalHeatSmoothedKernel hθ (ordinaryEffectivePath hm r₀
        (physicalScreeningOnSchedulePrefix m hm U q hℓ).operator start p) (x,y)).re
      let Y p := R^6*(physicalHeatSmoothedKernel hθ
        (ordinaryEffectivePath hm r₀ (physicalScreeningOnProduct m hm U q).operator T p) (x,y)).re
      (μ.real {p | Btail*z^2 < |centeredKernelStatistic μ Y p-centeredKernelStatistic μ X p|} ≤
        (2+|Real.log (1/2)|/Real.log a)*(2*Real.exp (-(J*L*z^2)))) ∧
      |(∫ p,Y p ∂μ)-(∫ p,X p ∂μ)| ≤ Bmean*(z₀^2+L⁻¹) := by
  obtain ⟨Btail,Bmean,hTail,hMean,h⟩ := exists_physicalLateGeometricPoint_bounds
    hm hδ hα hα' hc hA hz₁ hB hd hJ ha ha'
  refine ⟨Btail,Bmean,hTail,hMean,?_⟩
  intro Ω _ P _ φ W N ℓ hℓ q
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hℓ
  exact h φ W q

end FixedMass
