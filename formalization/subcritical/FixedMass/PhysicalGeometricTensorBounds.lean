import FixedMass.PhysicalNonlinearTensorSuffixFull
import FixedMass.PhysicalNonlinearClockWindow
import FixedMass.PhysicalLateStagePrefixBounds
import FixedMass.PhysicalNonlinearPathGap
import FixedMass.PhysicalTerminalScheduleGap

/-! The retained mixed tensor is evaluated at the genuine
geometric endpoint, with both endpoints on the original schedule. -/
open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass ENNReal Interval

noncomputable section
namespace FixedMass

set_option maxHeartbeats 6300000 in
set_option maxRecDepth 3000 in
theorem eventually_physicalGeometricTensor_bounds
    {m δ α c A z₁ strength c₀ J H₀ B d a : ℝ} (hm : 0 < m) (hδ : 0 < δ)
    (hα : 0 < α) (hα' : 2*α < 1) (hc : 0 < c) (hA : 1 ≤ A) (hz₁ : 0 < z₁)
    (hstrength : 0 < strength) (hc₀ : 0 < c₀) (hJ : 0 < J) (hH₀ : 0 ≤ H₀) (hB : 16 ≤ B) (hd : 0 < d) {Btest : ℝ} (hBtest : 0 < Btest)
    (ha : 1 < a) (ha' : Real.log a ≤ Real.log (4/3)) {k₀ : ℕ} (hk₀ : 1 ≤ k₀)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ L : ℝ in atTop,
      ∀ {N ℓ n : ℕ} (hN : ℓ+n ≤ N) (q : Fin N → ScreeningRadius)
      {r₀ ε start stop T z Bclamp : ℝ} (hr₀ : 0 < r₀) (hε : 0 < ε) (hBclamp : 0 ≤ Bclamp)
      (counterterm : ℝ), 0 < z → z ≤ 1 → roughThreshold strength L k₀ ≤ z → roughThreshold strength L k₀ ≤ z₁ →
      let t (j : ℕ) := (j:ℝ)*Real.log a
      let e (j : ℕ) := if j=ℓ+n then stop else t (j+1)
      let r (v : ℝ) := r₀*Real.exp v
      let hr (v : ℝ) := mul_pos hr₀ (Real.exp_pos v)
      let R := r T
      ∀ [Fact (0 < (1:ℝ)/R)],
      let U := clampedScreeningInitial hBclamp strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let μ := physicalScreeningProductLaw P L q
      let q' := q ∘ Fin.castLE hN
      (t ℓ ≤ start) → (start ≤ t (ℓ+1)) → start ≤ stop → stop ≤ T →
      (t (ℓ+n) ≤ stop) → (stop ≤ t (ℓ+n+1)) → R ≤ 1/2 → 2*Real.pi*R ≤ 1 → 4*(α*R^2) ≤ 1 →
      c₀*L^(-(20:ℝ)) ≤ r start/R →
      (∀ j, (q j).radius = screeningRadius r₀ a (j.val+1)) →
      (∀ j : Fin (ℓ+n), (q' j).width = B*(q' j).radius ∧ (q' j).width ≤ 8 ∧ 0 < (q' j).delta) →
      (∀ (j : ℕ) (hj : j ≤ ℓ+n), screeningScheduleInputReach (q' ∘ Fin.castLE hj)+ε*φ.radius ≤ H₀*r (t j)) →
      (∀ (j : ℕ) (hj : j ≤ ℓ+n), ∀ v ∈ Icc (t j) (e j), ∀ p,
        physicalScreeningGapAt m hm (hr v) δ
          ((physicalScreeningValidOnProduct hm U (q' ∘ Fin.castLE hj)).operator p)) →
      (∀ (j : ℕ) (hj : j ≤ ℓ+n) (v w : ℝ), v ∈ Icc (t j) (e j) →
        w ∈ Icc (roughThreshold strength L k₀) z₁ →
        physicalOrdinaryRoughTail P L m hm hr₀ hα U (q' ∘ Fin.castLE hj) v w ≤ A*Real.exp (-(c*L*w^2))) →
      (∀ j : Fin (ℓ+n), let q₀ := q' ∘ Fin.castLE (Nat.le_of_lt j.isLt);
        physicalScreeningProductLaw P L q₀ {p | screeningEnergy m hm (q' j)
          (physicalScreeningOnProduct m hm U q₀) p 0 < 5*(q' j).delta} ≤
        ENNReal.ofReal (Real.exp (-(d*L)))) →
      ∀ {I : Type} [Fintype I] (δ₀ : I → ℝ) (f k : I → C(UnitTorus, ℝ)) (s u : I → ℝ)
        (hs : ∀ i, α*cutoffTime r₀ stop ≤ s i)
        (hu : ∀ i, α*cutoffTime r₀ stop ≤ u i),
      (∀ v ≤ stop, ∀ x y, ‖physicalResidualTensorTest δ₀ f k s u (α*cutoffTime r₀ v) (x,y)‖ ≤
        (Btest/R^2)*coarsePolynomialWeight R x) →
      let η := r stop/R
      let M := (1+|Real.log c₀|+20+|Real.log strength|+1/2)*(1+Real.log L)
      let G := physicalMixedHeatTensorFunctional δ₀ f k s u
        (fun i ↦ (mul_pos hα (cutoffTime_pos hr₀ _)).le.trans (hs i))
        (fun i ↦ (mul_pos hα (cutoffTime_pos hr₀ _)).le.trans (hu i))
      let X p := G (ordinaryEffectivePath hm r₀
        (physicalScreeningOnSchedulePrefix m hm U q ((Nat.le_add_right ℓ n).trans hN)).operator start p)
      let Y p := G (ordinaryEffectivePath hm r₀
        (physicalScreeningOnSchedulePrefix m hm U q hN).operator stop p)
      (n:ℝ) ≤ 1+(|Real.log c₀|+20*Real.log L)/Real.log a ∧
      μ.real {p | 2*C*(((n:ℝ)+1)*M^4*(z/Real.sqrt L)*(1+Real.log L)^(2*k₀) +
        (D+48*Real.exp 1)*z^2*η^2*(1+|Real.log η|+|Real.log z|)^4)
        < |centeredKernelStatistic μ Y p-centeredKernelStatistic μ X p|} ≤
          ((n:ℝ)+1)*(8*Real.exp (-(J*L*z^2))) := by
  obtain ⟨C,hC,D,hD,hEarly⟩ := eventually_measure_physicalNonlinearTensorSuffix_full_rate hm hδ hα hα'
    hc hA hz₁ hstrength hc₀ hJ hH₀ hB hd hBtest ha hk₀ φ W
  refine ⟨C,hC,D,hD,?_⟩
  filter_upwards [hEarly] with L hEarly
  intro N ℓ n hN q r₀ ε start stop T z Bclamp hr₀ hε hBclamp counterterm hz hzOne hzLower hz₁Lower
    t e r hr R _ U μ q' hStart₀ hStart₁ hOrder hStopT hStop₀ hStop₁ hRhalf hRπ hRtime hLower
    hQ hStageGeo hReach hGap hRough hRare I _ δ₀ f k s u hs hu hTest η M G X Y
  have hR : 0 < R := hr T
  obtain ⟨a₀,b₀,ha₀,hb₀,hMon,hMeet,hLen,hWindow,hCut⟩ := exists_physicalNonlinear_clockWindow
    ha hStart₀ hStart₁ hOrder hStop₀ hStop₁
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
  let ν := physicalScreeningProductLaw P L q'
  let V := physicalScreeningSuffixSection m hm U q'
  have hQ' (j : Fin (ℓ+n)) : (q' j).radius = screeningRadius r₀ a (j.val+1) := hQ (Fin.castLE hN j)
  have hCutt (i : Fin n) : cutoffTime r₀ (a₀ i.succ) = (q' (Fin.natAdd ℓ i)).radius^2 := by
    rw [hQ' (Fin.natAdd ℓ i)]
    exact hCut r₀ i
  have hBothGap (i : Fin (n+1)) : ∀ᵐ ω ∂ν, ∀ v ∈ Icc (a₀ i) (b₀ i),
      physicalScreeningGapAt m hm (hr v) δ ((V i).operator ω) := by
    let hj : ℓ+i.val ≤ ℓ+n := by have := i.isLt; omega
    apply ae_physicalScreeningOnSchedulePrefix_gapOn_of_valid hm L U q' hj r hr _
    intro p v hv
    exact hGap (ℓ+i.val) hj v ⟨(hAleft i).trans hv.1,hv.2.trans_eq (hBright i)⟩ p
  have hAtStart (i : Fin (n+1)) : ∀ᵐ ω ∂ν, physicalScreeningGapAt m hm (hr (a₀ i)) δ ((V i).operator ω) :=
    (hBothGap i).mono fun _ h ↦ h (a₀ i) ⟨le_rfl,(hLen i).1⟩
  have hAllUpper (i : Fin (n+1)) : r (b₀ i) ≤ R :=
    hrMono ((hWindow i).2.2.trans hStopT)
  have hGeo (i : Fin (n+1)) : c₀*L^(-(20:ℝ)) ≤ r (b₀ i)/R ∧ r (b₀ i) ≤ 1/2 ∧
      2*Real.pi*r (b₀ i) ≤ 1 ∧ 4*(α*(r (b₀ i))^2) ≤ 1 := by
    have hLow := div_le_div_of_nonneg_right (hrMono (hWindow i).2.1) hR.le
    have hPi := (mul_le_mul_of_nonneg_left (hAllUpper i) (by positivity)).trans hRπ
    have hTime := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hr _).le (hAllUpper i) 2) hα.le) (by norm_num)).trans hRtime
    exact ⟨hLower.trans hLow,(hAllUpper i).trans hRhalf,hPi,hTime⟩
  have hAnchor : screeningRadius r₀ a (ℓ+n)/R ≤ η := by
    rw [← screeningRadius_log_time r₀ (zero_lt_one.trans ha)]
    exact div_le_div_of_nonneg_right (hrMono hStop₀) hR.le
  have hBefore (i : Fin (n+1)) :
      let h := Nat.add_le_add_left (Nat.le_of_lt_succ i.isLt) ℓ
      let q'' := q' ∘ Fin.castLE h
      let ν' := physicalScreeningProductLaw P L q''
      let V := physicalScreeningOnProduct m hm U q''
      screeningScheduleInputReach q''+ε*φ.radius ≤ H₀*r (b₀ i) ∧
      ∀ v ∈ Ioc (a₀ i) (b₀ i), ∀ (x : UnitTorus) (w : ℝ), w ∈ Icc (roughThreshold strength L k₀) z₁ →
        ν' (physicalRoughKernelGood (mul_pos hα (sq_pos_of_pos (hr v))) (r v) w
          (ordinaryEffectivePath hm r₀ V.operator v) x)ᶜ ≤ ENNReal.ofReal (A*Real.exp (-(c*L*w^2))) := by
    intro hj q'' ν' V'
    refine ⟨?_,?_⟩
    · refine (hReach (ℓ+i.val) hj).trans ?_
      exact mul_le_mul_of_nonneg_left (hrMono ((hAleft i).trans (hLen i).1)) hH₀
    · intro v hv x w hw
      have h := measure_physicalRoughKernelBad_eq_origin_tail φ W hm hr₀ hα hBclamp hε
        strength counterterm L q'' v w x
      exact h.trans_le (ENNReal.ofReal_le_ofReal (hRough _ hj v w
        ⟨(hAleft i).trans hv.1.le,hv.2.trans_eq (hBright i)⟩ hw))
  have hStage (i : Fin n) :
      let u := physicalStagePrefix q' (Fin.natAdd ℓ i)
      let j := u (Fin.last (Fin.natAdd ℓ i).val)
      let ρ := j.radius
      let ν' := physicalScreeningProductLaw P L u
      let U₀ := physicalScreeningPrefixSection m hm U u
      let U₁ := physicalScreeningOnProduct m hm U u
      screeningScheduleInputReach u+ε*φ.radius ≤ H₀*ρ ∧
      j.width = B*ρ ∧ j.width ≤ 8 ∧ 0 < j.delta ∧
      (∀ x, physicalScreeningProductLaw P L (u ∘ Fin.castSucc)
        {ω | screeningEnergy m hm j (physicalScreeningOnProduct m hm U (u ∘ Fin.castSucc)) ω x <
          5*j.delta} ≤ ENNReal.ofReal (Real.exp (-(d*L)))) ∧
      (∀ᵐ ω ∂ν', physicalScreeningGapAt m hm j.radius_pos δ (U₀.operator ω)) ∧
      (∀ᵐ ω ∂ν', physicalScreeningGapAt m hm j.radius_pos δ (U₁.operator ω)) := by
    intro u j ρ ν' U₀ U₁
    let k := Fin.natAdd ℓ i
    have hJ : j = q' k := congrArg q' (Fin.ext rfl)
    obtain ⟨hWidth,hSmall,hDelta⟩ := hStageGeo k
    have hZ : ρ = r (t (k.val+1)) := by
      change j.radius = _
      rw [hJ,hQ']
      exact (screeningRadius_log_time r₀ (zero_lt_one.trans ha) _).symm
    have hPreEq : u ∘ Fin.castSucc = q' ∘ Fin.castLE (Nat.le_of_lt k.isLt) := funext fun _ ↦ congrArg q' (Fin.ext rfl)
    have hRare' : physicalScreeningProductLaw P L (u ∘ Fin.castSucc)
        {p | screeningEnergy m hm j (physicalScreeningOnProduct m hm U (u ∘ Fin.castSucc)) p 0 < 5*j.delta} ≤
          ENNReal.ofReal (Real.exp (-(d*L))) := by simpa only [hPreEq,hJ] using hRare k
    have hPreTime : t (k.val+1) ∈ Icc (t k.val) (e k.val) :=
      ⟨ht (Nat.le_succ _),(if_neg k.isLt.ne).ge⟩
    have hPostTime : t (k.val+1) ∈ Icc (t (k.val+1)) (e (k.val+1)) := by
      refine ⟨le_rfl,?_⟩
      by_cases h : k.val+1=ℓ+n
      · have hStop' : t (k.val+1) ≤ stop := by rw [h]; exact hStop₀
        exact hStop'.trans_eq (if_pos h).symm
      · exact (ht (Nat.le_succ _)).trans_eq (if_neg h).symm
    have hPre := hGap k.val k.isLt.le _ hPreTime
    have hPost := hGap (k.val+1) k.isLt _ hPostTime
    have hValidPre (p) : physicalScreeningGapAt m hm j.radius_pos δ
        ((physicalScreeningValidOnProduct hm U (u ∘ Fin.castSucc)).operator p) := by
      rw [hPreEq]
      exact (physicalScreeningGapAt_congr_radius hm hZ _).2 (hPre p)
    have hValidPost (p) : physicalScreeningGapAt m hm j.radius_pos δ ((physicalScreeningValidOnProduct hm U u).operator p) :=
      (physicalScreeningGapAt_congr_radius hm hZ _).2 (hPost p)
    have hProb := physicalOrdinaryLastJump_probabilistic_bounds_of_valid φ W hm hBclamp hε
      strength counterterm L u _ hRare' hValidPre hValidPost
    refine ⟨?_,?_,(by simpa only [hJ] using hSmall),(by simpa only [hJ] using hDelta),hProb⟩
    · rw [hZ]
      exact hReach (k.val+1) k.isLt
    · change j.width = B*j.radius
      rwa [hJ]
  have hLen' (i : Fin (n+1)) : a₀ i ≤ b₀ i ∧ b₀ i-a₀ i ≤ Real.log (4/3) :=
    ⟨(hLen i).1,(hLen i).2.trans ha'⟩
  have h := hEarly hN hBclamp hε hr₀ hz hzOne hzLower hz₁Lower counterterm q hQ a₀ b₀ hMon hMeet hLen' hCutt
    (hb₀.trans_le hStopT) ((by simpa only [hb₀] using hAnchor)) hGeo hAtStart hBothGap hBefore hStage
    δ₀ f k s u (by simpa only [hb₀] using hs) (by simpa only [hb₀] using hu)
    (by simpa only [hb₀] using hTest)
  simpa only [ha₀,hb₀,if_pos rfl,Bool.false_eq_true,if_false] using h

end FixedMass
