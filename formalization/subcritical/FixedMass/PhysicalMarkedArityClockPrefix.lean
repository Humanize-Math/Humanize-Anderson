import FixedMass.PhysicalMarkedClockTailReadout
import FixedMass.PhysicalMarkedValidArityFromPoint
import FixedMass.PhysicalTerminalScheduleGeometry
import FixedMass.PhysicalNonlinearFrozenMoments

/-! Fixed moment control of the physical marked hierarchy on every
prefix of one reached Gaussian–Poisson screening clock. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass ENNReal Classical

noncomputable section
namespace FixedMass

local instance physicalMarkedArityClockPrefixUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem physicalScreeningPrefixes_comp_castLE {n j i : ℕ} (q : Fin n → ScreeningRadius)
    (fallback : ScreeningRadius) (hj : j ≤ n) (hi : i ≤ j) :
    physicalScreeningPrefixes q fallback j ∘ Fin.castLE hi = physicalScreeningPrefixes q fallback i := by
  rw [physicalScreeningPrefixes_of_le q fallback hj,physicalScreeningPrefixes_of_le q fallback (hi.trans hj)]
  funext k
  exact congrArg q (Fin.ext rfl)

set_option maxHeartbeats 6900000 in
set_option maxRecDepth 3000 in
theorem UnitTorusMollifier.exists_physicalMarkedArity_clock_prefix_of_rough
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (φ : UnitTorusMollifier)
    {m δ α c A G z₁ B d u₀ strength D : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1/4)
    (hα : 0 < α) (hα' : 2*α < 1) (hc : 0 < c) (hA : 1 ≤ A) (hz₁ : 0 < z₁)
    (hG : 0 ≤ G) (hB : 16 ≤ B) (hd : 0 < d) (hu₀ : 0 < u₀) (hStr : 0 < strength) (hD : 0 ≤ D)
    {k k₀ : ℕ} (hk : 0 < k) (hk₀ : 1 ≤ k₀) (e : Fin (k+1) × Bool ≃ Fin ((2*k+1)+1)) :
    ∃ C₀ L₀ : ℝ, 0 ≤ C₀ ∧ 1 ≤ L₀ ∧
      ∀ (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {n : ℕ} (q : Fin n → ScreeningRadius) (fallback : ScreeningRadius)
      (time : ℕ → ℝ) (hMon : Monotone time) {T L Binit ε counterterm : ℝ}
      (hBi : 0 ≤ Binit) (hε : 0 < ε), time 0 = 0 → time n ≤ T →
      L₀ ≤ L → roughThreshold strength L k₀ ≤ z₁ → ε < 1 → ε*(2*(φ.radius+3)) < 1 →
      Binit*u₀^2 ≤ 1/8 → |counterterm| * (u₀*ε)^2 ≤ 1/8 →
      let r₀ := u₀*ε
      let r (s : ℝ) := r₀*Real.exp s
      let hr (s : ℝ) := mul_pos (mul_pos hu₀ hε) (Real.exp_pos s)
      let z₀ := roughThreshold strength L k₀
      let β := coupling strength ε+r₀^2*|counterterm|
      let Q := physicalScreeningPrefixes q fallback
      let init := clampedScreeningInitial hBi strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let U (i : ℕ) := physicalScreeningValidOnProduct hm init (Q i)
      let raw (i : ℕ) := physicalScreeningOnProduct m hm init (Q i)
      let μ (i : ℕ) := physicalScreeningProductLaw P L (Q i)
      let e (i : ℕ) := if i=n then T else time (i+1)
      β ≤ D*(strength*L^(-1/2:ℝ)) → (n:ℝ) ≤ D*L →
      r T ≤ 1/2 → 2*Real.pi*(r T) ≤ 1 → 4*(α*(r T)^2) ≤ 1 →
      (∀ i : Fin n, (q i).radius = r (time (i.val+1)) ∧ (q i).width = B*(q i).radius ∧
        (q i).width ≤ 8 ∧ 0 < (q i).delta) →
      (∀ i ≤ n, e i-time i ≤ Real.log (4/3)) →
      (∀ i ≤ n, screeningScheduleInputReach (Q i)+ε*φ.radius ≤ G*r (time i)) →
      (∀ i ≤ n, (r (e i))^2 ≤ (1+δ/2)*(r (time i))^2) →
      (∀ i ≤ n, ∀ ω, physicalScreeningGapAt m hm (hr (time i)) (3*δ) ((U i).operator ω)) →
      (∀ i ≤ n, ∀ s ∈ Icc (time i) (e i), ∀ z ∈ Icc z₀ z₁,
        physicalOrdinaryRoughTail P L m hm (mul_pos hu₀ hε) hα init (Q i) s z ≤ Real.exp (-(c*L*z^2))) →
      (∀ i (hi : i < n), let b := q ⟨i,hi⟩
        (μ i) {ω | screeningEnergy m hm b (raw i) ω 0 < 5*b.delta} ≤ ENNReal.ofReal (Real.exp (-(d*L)))) →
      ∀ j ≤ n, ∀ s ∈ Icc (time j) (e j),
        let ht := mul_pos hα (cutoffTime_pos (mul_pos hu₀ hε) s)
        let V := ordinaryEffectivePath hm r₀ (U j).operator s
        let J := effectiveMarked (cutoffGreenLog m hm r₀ s) ∘ (U j).operator
        physicalMarkedArityProfile (μ j) ht V J (r s) 8 (k+1) ≤ ENNReal.ofReal
          (C₀*(1+Real.log L)^((k+1)*(k₀+4)+4*(2*k+1)+8)*(strength*L^(-1/2:ℝ))^(k+1)) := by
  obtain ⟨D₀,L₁,hD₀,hL₁,hMoment⟩ := φ.exists_eLpNorm_physicalMarkedSchedulePoint_threshold (P := P)
    hm hδ hδsmall hα hα' hc hA hz₁ hG hB hd hu₀ hStr hD k₀ (k+1) (Nat.succ_pos k)
  obtain ⟨C₀,L₂,hC₀,hL₂,hArity⟩ := exists_physicalMarkedValidArity_polylog_of_centered_point_and_rough
    (P := P) (k₀ := k₀) (k₁ := k₀+4) hm hδ hα hG hc hStr (B := D₀) hD₀ hk hk₀ (Nat.le_add_right _ _) e
  refine ⟨C₀,max L₁ L₂,hC₀,hL₁.trans (le_max_left _ _),?_⟩
  intro W n q fallback time hMon T L Binit ε counterterm hBi hε hZero hT hL hZ hε₁ hClear hSize hTerm
    r₀ r hr z₀ β Q init U raw μ next hBeta hCount hHalf hπ hTime hStages hLen hReach hRatio hPost hTail hRare
    j hj s hs ht V J
  have hr₀ : 0 < r₀ := mul_pos hu₀ hε
  have hMonR : Monotone r := fun _ _ hab => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hab) hr₀.le
  have hNext (i : ℕ) (hi : i ≤ n) : next i ≤ T := by
    rcases hi.lt_or_eq with hi' | hi'
    · exact (if_neg hi'.ne).le.trans ((hMon (Nat.succ_le_of_lt hi')).trans hT)
    · subst i
      exact (if_pos rfl).le
  have hsT : s ≤ T := hs.2.trans (hNext j hj)
  have hrS := hMonR hsT
  have hHalf' := hrS.trans hHalf
  have hπ' := (mul_le_mul_of_nonneg_left hrS (by positivity : 0 ≤ 2*Real.pi)).trans hπ
  have hTime' := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (hr s).le hrS 2) hα.le) (by norm_num : (0:ℝ) ≤ 4)).trans hTime
  have hGap (i : ℕ) (hi : i≤n) (v : ℝ) (hv : v ∈ Icc (time i) (next i)) (ω) :
      physicalScreeningGapAt m hm (hr v) δ ((U i).operator ω) :=
    physicalScreeningGapAt_between hm (hr (time i)) (hr v) hδ (hMonR hv.1)
      ((pow_le_pow_left₀ (hr v).le (hMonR hv.2) 2).trans (hRatio i hi)) _ (hPost i hi ω)
  let a (i : Fin (j+1)) := time i.val
  have ha : Monotone a := fun _ _ h => hMon h
  let E := markedScheduleIntervalEnd a s
  have hSmaller (i : Fin (j+1)) : E i ≤ next i.val := by
    by_cases h : i.val < j
    · have h' : i.val < n := h.trans_le hj
      simp only [E,markedScheduleIntervalEnd,dif_pos h,next,if_neg h'.ne,a,Fin.val_succ]
      exact le_rfl
    · have hi : i = Fin.last j := Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ i.isLt) (Nat.le_of_not_gt h))
      subst i
      simpa only [E,markedScheduleIntervalEnd_last,Fin.val_last] using hs.2
  have hQ (i : Fin (j+1)) : Q j ∘ Fin.castLE (Nat.le_of_lt_succ i.isLt) = Q i.val :=
    physicalScreeningPrefixes_comp_castLE q fallback hj _
  have hStages' (i : Fin j) : (Q j i).radius = r (a i.succ) ∧ (Q j i).width = B*(Q j i).radius ∧
      (Q j i).width ≤ 8 ∧ 0 < (Q j i).delta := by
    rw [show Q j i = q (Fin.castLE hj i) from congrFun (physicalScreeningPrefixes_of_le q fallback hj) i]
    exact hStages (Fin.castLE hj i)
  have hLen' (i : Fin (j+1)) : E i-a i ≤ Real.log (4/3) :=
    (sub_le_sub_right (hSmaller i) _).trans (hLen i.val ((Nat.le_of_lt_succ i.isLt).trans hj))
  have hReach' (i : Fin (j+1)) : screeningScheduleInputReach (Q j ∘ Fin.castLE (Nat.le_of_lt_succ i.isLt))+
      ε*φ.radius ≤ G*r (a i) := by
    rw [hQ]
    exact hReach i.val ((Nat.le_of_lt_succ i.isLt).trans hj)
  have hGap' (i : Fin (j+1)) : ∀ᵐ ω ∂physicalScreeningProductLaw P L (Q j ∘ Fin.castLE (Nat.le_of_lt_succ i.isLt)),
      ∀ v ∈ Icc (a i) (E i), physicalScreeningGapAt m hm (hr v) δ
        ((physicalScreeningOnProduct m hm init (Q j ∘ Fin.castLE (Nat.le_of_lt_succ i.isLt))).operator ω) := by
    rw [hQ]
    filter_upwards [ae_validScreeningSample_eq P L (Q i.val)] with ω hω v hv
    have h := hGap i.val ((Nat.le_of_lt_succ i.isLt).trans hj) v ⟨hv.1,hv.2.trans (hSmaller i)⟩ ω
    change physicalScreeningGapAt m hm (hr v) δ ((physicalScreeningValidOnProduct hm init (Q i.val)).operator ω) at h
    rwa [physicalScreeningValidOnProduct_operator,hω,id_eq] at h
  have hTail' (i : Fin (j+1)) (v : ℝ) (hv : v ∈ Ioc (a i) (E i)) (x : UnitTorus) (z : ℝ)
      (hz : z ∈ Icc z₀ z₁) : let Qi := Q j ∘ Fin.castLE (Nat.le_of_lt_succ i.isLt)
      (physicalScreeningProductLaw P L Qi) (physicalRoughKernelGood (mul_pos hα (sq_pos_of_pos (hr v)))
        (r v) z (ordinaryEffectivePath hm r₀ (physicalScreeningOnProduct m hm init Qi).operator v) x)ᶜ ≤
        ENNReal.ofReal (A*Real.exp (-(c*L*z^2))) := by
    intro Qi
    have hQi : Qi=Q i.val := hQ i
    rw [hQi]
    have h := hTail i.val ((Nat.le_of_lt_succ i.isLt).trans hj) v ⟨hv.1.le,hv.2.trans (hSmaller i)⟩ z hz
    refine (physicalMarkedClock_roughTail_at_center_le P φ W hm hr₀ hα hε hBi strength counterterm L
      (Q i.val) v z x _ h).trans (ENNReal.ofReal_le_ofReal ?_)
    exact le_mul_of_one_le_left (Real.exp_nonneg _) hA
  have hRare' (i : Fin j) (x : UnitTorus) :
      let Qi := Q j ∘ Fin.castLE (Nat.le_of_lt_succ i.castSucc.isLt)
      (physicalScreeningProductLaw P L Qi) {ω | screeningEnergy m hm (Q j i)
        (physicalScreeningOnProduct m hm init Qi) ω x < 5*(Q j i).delta} ≤ ENNReal.ofReal (Real.exp (-(d*L))) := by
    intro Qi
    have ha₀ : Qi = Q i.val := hQ i.castSucc
    have ha₁ : Q j i = q ⟨i.val,i.isLt.trans_le hj⟩ := congrFun (physicalScreeningPrefixes_of_le q fallback hj) i
    rw [ha₀,ha₁]
    exact physicalMarkedClock_activation_at_center_le P φ W hm hε hBi strength counterterm L (Q i.val)
      (q ⟨i.val,i.isLt.trans_le hj⟩) x _ (hRare i.val (i.isLt.trans_le hj))
  have hMo := hMoment W (Q j) a ha hBi hε hZero hs.1 ((le_max_left _ _).trans hL) hZ hε₁ hClear hSize hTerm
    hBeta ((Nat.cast_le.mpr hj).trans hCount) hHalf' hπ' hTime' hStages' hLen' hReach' hGap' hTail' hRare'
  have hz : z₀ ∈ Icc z₀ z₁ := ⟨le_rfl,hZ⟩
  let ht' := mul_pos hα (sq_pos_of_pos (hr s))
  have hOrig := hTail j hj s hs z₀ hz
  have hρ := physicalMarkedClock_roughTail_at_center_le P φ W hm hr₀ hα hε hBi strength counterterm L (Q j) s z₀
  have hRV : ordinaryEffectivePath hm r₀ (raw j).operator s =
      effectivePotential (cutoffGreen m (r s^2) hm (pow_pos (hr s) 2)) ∘ (raw j).operator :=
    ordinaryEffectivePath_eq_at_logRadius hm hr₀ (raw j).operator s
  have hTailOut (x : UnitTorus) : (μ j) (physicalRoughKernelGood ht' (r s) z₀
      (effectivePotential (cutoffGreen m (r s^2) hm (pow_pos (hr s) 2)) ∘ (raw j).operator) x)ᶜ ≤
        ENNReal.ofReal (Real.exp (-(c*L*z₀^2))) := by rw [← hRV]; exact hρ x _ hOrig
  have hReachOut := (hReach j hj).trans (mul_le_mul_of_nonneg_left (hMonR hs.1) hG)
  have hZ' : 0 ≤ roughThreshold strength L (k₀+4) := by
    have hL₀ : 1 ≤ L := hL₁.trans ((le_max_left _ _).trans hL)
    have hlog := Real.log_nonneg hL₀
    unfold roughThreshold
    positivity
  have hP (y : UnitTorus) := (hMo y).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hZ' (by norm_num : (1:ℝ) ≤ 2)) hD₀))
  have hP' (y : UnitTorus) := hP y
  have hCast : ((k+1:ℕ):ℝ≥0∞) = (k:ℝ≥0∞)+1 := by norm_cast
  simp only [hCast] at hP'
  have hM := hArity φ W hBi hε (hr s) ((le_max_right _ _).trans hL) (hHalf'.trans (by norm_num))
    hπ' hTime' counterterm (Q j) hReachOut (hGap j hj s hs) hTailOut hP'
  have hK : cutoffGreenLog m hm r₀ s = cutoffGreen m (r s^2) hm (pow_pos (hr s) 2) := by
    rw [cutoffGreenLog,cutoffTime_eq_logRadius_sq,cutoffGreenPath_of_pos hm (sq_pos_of_pos (hr s))]
  have hV : V = effectivePotential (cutoffGreen m (r s^2) hm (pow_pos (hr s) 2)) ∘ (U j).operator :=
    ordinaryEffectivePath_eq_at_logRadius hm hr₀ (U j).operator s
  have hJ : J = effectiveMarked (cutoffGreen m (r s^2) hm (pow_pos (hr s) 2)) ∘ (U j).operator := by
    change effectiveMarked (cutoffGreenLog m hm r₀ s) ∘ (U j).operator = _
    rw [hK]
  have hTimeEq : α*cutoffTime r₀ s = α*(r s)^2 := congrArg (α*·) (cutoffTime_eq_logRadius_sq r₀ s)
  have hHEq {t u : ℝ} (ht : 0 < t) (hu : 0 < u) (h : t=u) :
      physicalMarkedArityProfile (μ j) ht V J (r s) 8 (k+1) =
        physicalMarkedArityProfile (μ j) hu V J (r s) 8 (k+1) := by subst u; rfl
  rw [hHEq ht ht' hTimeEq,hV,hJ]
  exact hM

end FixedMass
