import FixedMass.PhysicalMarkedScheduleState
import FixedMass.PhysicalMarkedPathMoments
import FixedMass.PhysicalMarkedPointInitial
import FixedMass.PhysicalMarkedPointJump

/-! The initial term, continuous segments, and marked jumps are all
centered under the actual common Gaussian–Poisson path law. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal FixedMass Interval

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def markedScheduleIntervalEnd {n : ℕ} (a : Fin (n+1) → ℝ) (T : ℝ) (i : Fin (n+1)) : ℝ :=
  if h : i.val < n then a (⟨i.val,h⟩ : Fin n).succ else T

@[simp] theorem markedScheduleIntervalEnd_castSucc {n : ℕ} (a : Fin (n+1) → ℝ) (T : ℝ) (i : Fin n) :
    markedScheduleIntervalEnd a T i.castSucc = a i.succ := dif_pos i.isLt

@[simp] theorem markedScheduleIntervalEnd_last {n : ℕ} (a : Fin (n+1) → ℝ) (T : ℝ) :
    markedScheduleIntervalEnd a T (Fin.last n) = T := dif_neg (lt_irrefl n)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 3000 in
theorem UnitTorusMollifier.exists_eLpNorm_physicalMarkedSchedulePoint_centered
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (φ : UnitTorusMollifier)
    {m δ α c A z₁ T₀ B d u₀ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1/4)
    (hα : 0 < α) (hα' : 2*α < 1) (hc : 0 < c) (hA : 1 ≤ A) (hz₁ : 0 < z₁)
    (hT₀ : 0 ≤ T₀) (hB : 16 ≤ B) (hd : 0 < d) (hu₀ : 0 < u₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) {n : ℕ} (q : Fin n → ScreeningRadius)
      (a : Fin (n+1) → ℝ) (ha : Monotone a) {T L Binit ε strength counterterm z₀ : ℝ}
      (hBi : 0 ≤ Binit) (hε : 0 < ε), a 0 = 0 → a (Fin.last n) ≤ T →
      1 ≤ L → 0 ≤ z₀ → z₀ ≤ z₁ → 0 < strength → ε < 1 → ε*(2*(φ.radius+3)) < 1 →
      Binit*u₀^2 ≤ 1/8 → |counterterm| * (u₀*ε)^2 ≤ 1/8 →
      let r₀ := u₀*ε
      let r := r₀*Real.exp T
      r ≤ 1/2 → 2*Real.pi*r ≤ 1 → 4*(α*r^2) ≤ 1 →
      (∀ i : Fin n, (q i).radius = r₀*Real.exp (a i.succ) ∧ (q i).width = B*(q i).radius ∧
        (q i).width ≤ 8 ∧ 0 < (q i).delta) →
      let U := clampedScreeningInitial hBi strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let μ := physicalScreeningProductLaw P L q
      let Q (i : Fin (n+1)) := q ∘ Fin.castLE (Nat.le_of_lt_succ i.isLt)
      let U' (i : Fin (n+1)) := physicalScreeningOnProduct m hm U (Q i)
      let μ' (i : Fin (n+1)) := physicalScreeningProductLaw P L (Q i)
      let e := markedScheduleIntervalEnd a T
      (∀ i, e i-a i ≤ Real.log (4/3)) →
      (∀ i, screeningScheduleInputReach (Q i)+ε*φ.radius ≤ T₀*(r₀*Real.exp (a i))) →
      (∀ i, ∀ᵐ ω ∂μ' i, ∀ s ∈ Icc (a i) (e i), physicalScreeningGapAt m hm
        (mul_pos (mul_pos hu₀ hε) (Real.exp_pos s)) δ ((U' i).operator ω)) →
      (∀ i, ∀ s ∈ Ioc (a i) (e i), ∀ (x : UnitTorus) (z : ℝ), z ∈ Icc z₀ z₁ →
        (μ' i) (physicalRoughKernelGood (mul_pos hα (sq_pos_of_pos (mul_pos (mul_pos hu₀ hε) (Real.exp_pos s))))
          (r₀*Real.exp s) z (ordinaryEffectivePath hm r₀ (U' i).operator s) x)ᶜ ≤
          ENNReal.ofReal (A*Real.exp (-(c*L*z^2)))) →
      (∀ (i : Fin n) x, (μ' i.castSucc)
        {ω | screeningEnergy m hm (q i) (U' i.castSucc) ω x < 5*(q i).delta} ≤
          ENNReal.ofReal (Real.exp (-(d*L)))) →
      ∀ (y : UnitTorus) {p : ℕ}, 0 < p →
      let hr₀ := mul_pos hu₀ hε
      let hOut := mul_pos hα (sq_pos_of_pos (mul_pos hr₀ (Real.exp_pos T)))
      let X := physicalNormalizedMarkedPointState hm hr₀ hOut (physicalScreeningOnProduct m hm U q) r 0 y T
      let β := coupling strength ε+r₀^2*|counterterm|
      eLpNorm (centeredKernelStatistic μ X) p μ ≤ ENNReal.ofReal
        (C*((β+β^2)*(p:ℝ)+Real.sqrt p*(1+Real.log L)^4*(z₀+1/Real.sqrt L)+
          (n:ℝ)*Real.exp (-((min (d/2) 1)*L/(p:ℝ))))) := by
  obtain ⟨C₀,hC₀,hInitial⟩ := φ.exists_eLpNorm_physicalMarkedPointInitial_centered hm hδ hδsmall hα hα' hu₀
  obtain ⟨Cf,hCf,hFlow⟩ := exists_eLpNorm_physicalMarkedPointIncrement_centered (P := P) hm hδ hα hα' hc hA hz₁ hT₀
  obtain ⟨Cj,hCj,hJump⟩ := exists_eLpNorm_physicalMarkedLastJumpPoint_centered hm hδ hα hα' hB hd
  let C := C₀+Cf+Cj
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro W n q a ha T L Binit ε strength counterterm z₀ hBi hε hZero hT hL hz₀ hzUp hStr hε₁ hClear
    hSize hTerm r₀ r hrHalf hπ hTime hStages U μ Q U' μ' e hLen hReach hGap hTail hRare y p hp hr₀ hOut X β
  have hr : 0 < r := mul_pos hr₀ (Real.exp_pos _)
  have hMon : Monotone (fun s : ℝ => r₀*Real.exp s) := fun _ _ h =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h) hr₀.le
  have hEnd (i : Fin (n+1)) : a i ≤ e i ∧ e i ≤ T := by
    by_cases h : i.val < n
    · have hEq : (⟨i.val,h⟩ : Fin n).castSucc = i := Fin.ext rfl
      change a i ≤ markedScheduleIntervalEnd a T i ∧ markedScheduleIntervalEnd a T i ≤ T
      unfold markedScheduleIntervalEnd
      rw [dif_pos h]
      exact ⟨(congrArg a hEq).symm.le.trans (ha (Nat.le_succ i.val)), (ha (Fin.le_last _)).trans hT⟩
    · have hEq : i = Fin.last n := Fin.ext
        (Nat.le_antisymm (Nat.le_of_lt_succ i.isLt) (Nat.le_of_not_gt h))
      simp only [e,hEq,markedScheduleIntervalEnd_last,hT,le_refl,and_self]
  have hπ' (s : ℝ) (hs : s ≤ T) : 2*Real.pi*(r₀*Real.exp s) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (hMon hs) (by positivity)).trans hπ
  have hTime' (s : ℝ) (hs : s ≤ T) : 4*(α*(r₀*Real.exp s)^2) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ (hMon hs) 2)
      hα.le) (by norm_num)).trans hTime
    exact (mul_pos hr₀ (Real.exp_pos _)).le
  let K := physicalNormalizedMarkedScheduleState hm hr₀ hOut U q r 0 y
  have hK (i : Fin (n+1)) (v : ℝ) : Measurable (K i v) :=
    measurable_physicalNormalizedMarkedPointState hm hr₀ hOut _ r 0 y v
  have hPr (i : Fin (n+1)) : MeasurePreserving (screeningPrefixView (Nat.le_of_lt_succ i.isLt)) μ (μ' i) :=
    measurePreserving_screeningPrefixView P L (Nat.le_of_lt_succ i.isLt) q
  have hComp (i : Fin (n+1)) (v : ℝ) : K i v =
      physicalNormalizedMarkedPointState hm hr₀ hOut (U' i) r 0 y v ∘ screeningPrefixView (Nat.le_of_lt_succ i.isLt) :=
    physicalNormalizedMarkedScheduleState_comp_prefix hm hr₀ hOut U q r 0 y i v
  have hFull (i : Fin (n+1)) (s : ℝ) (hs : s ∈ Icc (a i) (e i)) : ∀ᵐ ω ∂μ,
      physicalScreeningGapAt m hm (mul_pos hr₀ (Real.exp_pos s)) δ
        ((physicalScreeningOnSchedulePrefix m hm U q (Nat.le_of_lt_succ i.isLt)).operator ω) := by
    have h := (hPr i).quasiMeasurePreserving.ae ((hGap i).mono fun _ h => h s hs)
    simpa only [physicalScreeningOnSchedulePrefix_operator,physicalScreeningPrefixOperator] using h
  have hKI (i : Fin (n+1)) (s : ℝ) (hs : s ∈ Icc (a i) (e i)) : Integrable (K i s) μ :=
    integrable_physicalNormalizedMarkedPointState_of_gap hm hr₀ hOut hδ _ r 0 y s (hFull i s hs)
  let B₀ := C₀*(β+β^2)*(p:ℝ)
  let Bf := Cf*Real.sqrt p*(1+Real.log L)^4*(z₀+1/Real.sqrt L)
  let Bj := Cj*Real.exp (-((min (d/2) 1)*L/(p:ℝ)))
  have hβ : 0 ≤ β := add_nonneg (div_nonneg hStr.le (Real.sqrt_nonneg _)) (by positivity)
  have hB₀ : 0 ≤ B₀ := by dsimp only [B₀]; positivity
  have hBf : 0 ≤ Bf := by dsimp only [Bf]; positivity
  have hBj : 0 ≤ Bj := by dsimp only [Bj]; positivity
  have hInitial' : eLpNorm (centeredKernelStatistic μ (K 0 (a 0))) p μ ≤ ENNReal.ofReal B₀ := by
    have hT₀' : 0 ≤ T := by rw [← hZero]; exact (ha (Fin.zero_le _)).trans hT
    have hr₀r : r₀ ≤ r := by simpa only [Real.exp_zero,mul_one] using hMon hT₀'
    have hπ₀ : 2*Real.pi*r₀ ≤ 1 := by simpa only [Real.exp_zero,mul_one] using hπ' 0 hT₀'
    have hTime₀ : 2*(α*r₀^2) ≤ 1 := by
      have h := hTime' 0 hT₀'
      simp only [Real.exp_zero,mul_one] at h
      linarith only [h,show 0 ≤ α*r₀^2 by positivity]
    have h := hInitial W hBi hε hr hStr hε₁ hClear hSize hTerm hr₀r hrHalf hπ₀ hTime₀ 0 y hp
    let F (ω : Ω) := r^4*(physicalHeatSmoothedKernel hOut
      (effectiveMarked (cutoffGreen m (r₀^2) hm (pow_pos hr₀ 2)) (U.operator ω)) (0,y)).re
    have hF : Measurable F := by
      have hG := measurable_physicalNormalizedMarkedPointState hm hr₀ hOut U r 0 y 0
      have hG₀ : physicalNormalizedMarkedPointState hm hr₀ hOut U r 0 y 0 = F := by
        funext ω
        rw [physicalNormalizedMarkedPointState_eq_at_logRadius]
        simp only [F,Real.exp_zero,mul_one]
        rfl
      exact hG₀ ▸ hG
    rw [hZero]
    dsimp only [K]
    rw [physicalNormalizedMarkedScheduleState_initial]
    change eLpNorm (centeredKernelStatistic μ (F ∘ Prod.fst)) p μ ≤ _
    rwa [eLpNorm_centeredKernelStatistic_comp_measurePreserving (measurePreserving_physicalScreeningProductLaw_fst P L q) F hF]
  have hFlow' (i : Fin (n+1)) : eLpNorm (centeredKernelStatistic μ (fun ω => K i (e i) ω-K i (a i) ω)) p μ ≤
      ENNReal.ofReal ((∫ s in a i..e i,Real.exp (-(2*(T-s))))*Bf) := by
    let F (ω : Ω × (Fin i.val → UnitTorusCandidate)) :=
      physicalNormalizedMarkedPointState hm hr₀ hOut (U' i) r 0 y (e i) ω-
      physicalNormalizedMarkedPointState hm hr₀ hOut (U' i) r 0 y (a i) ω
    have hFm : Measurable F := (measurable_physicalNormalizedMarkedPointState hm hr₀ hOut (U' i) r 0 y (e i)).sub
      (measurable_physicalNormalizedMarkedPointState hm hr₀ hOut (U' i) r 0 y (a i))
    have h := hFlow φ W hBi hε hr₀ hL hz₀ hzUp (hEnd i).1 (hEnd i).2 (hLen i) hrHalf
      (hπ' _ (hEnd i).2) (hTime' _ (hEnd i).2) strength counterterm (Q i) (hReach i) (hGap i) (hTail i) y hp
    simp_rw [hComp i]
    change eLpNorm (centeredKernelStatistic μ (F ∘ screeningPrefixView _)) p μ ≤ _
    rw [eLpNorm_centeredKernelStatistic_comp_measurePreserving (hPr i) F hFm]
    simpa only [F,physicalNormalizedMarkedPointState,mul_sub] using h
  have hJump' (i : Fin n) : eLpNorm (centeredKernelStatistic μ (fun ω => K i.succ (a i.succ) ω-K i.castSucc (a i.succ) ω)) p μ ≤
      ENNReal.ofReal Bj := by
    let Q' := physicalStagePrefix q i
    have hQi : Q' (Fin.last i.val) = q i := congrArg q (Fin.ext rfl)
    have hQpre : Q' ∘ Fin.castSucc = Q i.castSucc := funext fun j => congrArg q (Fin.ext rfl)
    obtain ⟨hρ,hWidth,hSmall,hΔ⟩ := hStages i
    have hJumpρ : (Q' (Fin.last i.val)).radius = r₀*Real.exp (a i.succ) := by rw [hQi]; exact hρ
    have hGapEq {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (h : s = t) (V : UnitTorusOperator) :
        physicalScreeningGapAt m hm hs δ V ↔ physicalScreeningGapAt m hm ht δ V := by subst t; rfl
    let U₀' := physicalScreeningPrefixSection m hm U Q'
    let U₁' := physicalScreeningOnProduct m hm U Q'
    let τ := (Q' (Fin.last i.val)).radius_pos
    have hPre : ∀ᵐ ω ∂μ' i.castSucc, physicalScreeningGapAt m hm τ δ ((U' i.castSucc).operator ω) :=
      (hGap i.castSucc).mono fun ω hω => (hGapEq τ (mul_pos hr₀ (Real.exp_pos _)) hJumpρ _).2
        (hω _ ⟨ha (Nat.le_succ i.val),by simp [e]⟩)
    have hGap₀' : ∀ᵐ ω ∂μ' i.succ, physicalScreeningGapAt m hm τ δ (U₀'.operator ω) := by
      have hPr' := measurePreserving_screeningPrefixView P L (Nat.le_succ i.val) Q'
      have hQpre' : Q' ∘ Fin.castLE (Nat.le_succ i.val) = Q i.castSucc :=
        funext fun j => congrArg q (Fin.ext rfl)
      rw [hQpre'] at hPr'
      have h := hPr'.quasiMeasurePreserving.ae hPre
      simpa only [U₀',physicalScreeningPrefixSection,ScreeningPotentialSection.operator_reindex,hQpre] using h
    have hGap₁' : ∀ᵐ ω ∂μ' i.succ, physicalScreeningGapAt m hm τ δ (U₁'.operator ω) :=
      (hGap i.succ).mono fun ω hω => (hGapEq τ (mul_pos hr₀ (Real.exp_pos _)) hJumpρ _).2
        (hω _ ⟨le_rfl,(hEnd i.succ).1⟩)
    have hAi : a i.succ ≤ T := (hEnd i.succ).1.trans (hEnd i.succ).2
    have hRP : (Q' (Fin.last i.val)).radius ≤ r := by rw [hJumpρ]; exact hMon hAi
    have hπP : 2*Real.pi*(Q' (Fin.last i.val)).radius ≤ 1 := by rw [hJumpρ]; exact hπ' _ hAi
    have hTimeP : 4*(α*(Q' (Fin.last i.val)).radius^2) ≤ 1 := by rw [hJumpρ]; exact hTime' _ hAi
    have hRare' (x : UnitTorus) : physicalScreeningProductLaw P L (Q' ∘ Fin.castSucc)
        {ω | screeningEnergy m hm (Q' (Fin.last i.val)) (physicalScreeningOnProduct m hm U (Q' ∘ Fin.castSucc))
          ω x < 5*(Q' (Fin.last i.val)).delta} ≤ ENNReal.ofReal (Real.exp (-(d*L))) := by
      simpa only [hQi,hQpre] using hRare i x
    have h := hJump P U Q' hL hr hrHalf (by simpa only [hQi] using hWidth) (by simpa only [hQi] using hSmall)
      (by simpa only [hQi] using hΔ) hRP hπP hTimeP hRare' hGap₀' hGap₁' 0 y hp
    let F (ω : Ω × (Fin (i.val+1) → UnitTorusCandidate)) :=
      r^4*(physicalMarkedLastJumpKernel hm (q i).radius_pos hOut U₀' U₁' ((0,y),ω)).re
    have hFm : Measurable F := (Complex.continuous_re.measurable.comp
      ((measurable_physicalMarkedLastJumpKernel hm (q i).radius_pos hOut U₀' U₁').comp
        (measurable_const.prodMk measurable_id))).const_mul _
    rw [physicalNormalizedMarkedScheduleState_jump hm hr₀ hOut U q r 0 y i _ hρ]
    change eLpNorm (centeredKernelStatistic μ (F ∘ screeningPrefixView i.isLt)) p μ ≤ _
    rw [eLpNorm_centeredKernelStatistic_comp_measurePreserving (hPr i.succ) F hFm]
    convert h using 1
  have h := eLpNorm_centered_markedPath_le μ a ha hT K hK
    (fun i => hKI i _ ⟨le_rfl,(hEnd i).1⟩)
    (fun i => hKI i.castSucc _ ⟨ha (Nat.le_succ i.val),by simp [e]⟩)
    (hKI (Fin.last n) T ⟨hT,by simp [e]⟩) hp hB₀ hBf hBj hInitial'
    (fun i => by simpa only [e,markedScheduleIntervalEnd_castSucc] using hFlow' i.castSucc) hJump'
    (by simpa only [e,markedScheduleIntervalEnd_last] using hFlow' (Fin.last n))
  have hFin : K (Fin.last n) T = X := physicalNormalizedMarkedScheduleState_terminal hm hr₀ hOut U q r 0 y T
  rw [hFin] at h
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  dsimp only [C,B₀,Bf,Bj]
  have h₀ := mul_le_mul_of_nonneg_right (show C₀ ≤ C₀+Cf+Cj by linarith only [hCf,hCj])
    (show 0 ≤ (β+β^2)*(p:ℝ) by positivity)
  have h₁ := mul_le_mul_of_nonneg_right (show Cf/2 ≤ C₀+Cf+Cj by linarith only [hC₀,hCf,hCj])
    (show 0 ≤ Real.sqrt p*(1+Real.log L)^4*(z₀+1/Real.sqrt L) by positivity)
  have h₂ := mul_le_mul_of_nonneg_right (show Cj ≤ C₀+Cf+Cj by linarith only [hC₀,hCf])
    (show 0 ≤ (n:ℝ)*Real.exp (-((min (d/2) 1)*L/(p:ℝ))) by positivity)
  calc
    _ = C₀*((β+β^2)*(p:ℝ))+(Cf/2)*(Real.sqrt p*(1+Real.log L)^4*(z₀+1/Real.sqrt L))+
        Cj*((n:ℝ)*Real.exp (-((min (d/2) 1)*L/(p:ℝ)))) := by ring
    _ ≤ _ := (add_le_add (add_le_add h₀ h₁) h₂).trans_eq (by ring)

end FixedMass
