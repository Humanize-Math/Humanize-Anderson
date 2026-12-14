import FixedMass.PhysicalNonlinearEarlyPointWindow
import FixedMass.PhysicalNonlinearScreenedSuffixTail
import FixedMass.PhysicalNonlinearPointRemainder

/-! The screened early point remainder with all interval and jump tails
specialized to its physical half-heat test. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass ENNReal

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3000 in
theorem eventually_measure_physicalNonlinearEarlyPointSuffix_rate
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m δ α c A z₁ strength c₀ J H₀ g δrate : ℝ} (hm : 0 < m) (hδ : 0 < δ)
    (hα : 0 < α) (hα' : 2*α < 1) (hc : 0 < c) (hA : 1 ≤ A) (hz₁ : 0 < z₁)
    (hstrength : 0 < strength) (hc₀ : 0 < c₀) (hJ : 0 < J) (hH₀ : 0 ≤ H₀)
    (hg : 16 ≤ g) (hδrate : 0 < δrate) {a₀ : ℝ} (ha₀ : 1 < a₀) {k₀ : ℕ} (hk₀ : 1 ≤ k₀)
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ L : ℝ in atTop,
    ∀ {ℓ n : ℕ} {B ε r₀ z u : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) (hr₀ : 0 < r₀),
    0 < z → z ≤ 1 → roughThreshold strength L k₀ ≤ z → roughThreshold strength L k₀ ≤ z₁ →
    ∀ (counterterm : ℝ) (q : Fin (ℓ+n) → ScreeningRadius),
      (∀ i, (q i).radius = screeningRadius r₀ a₀ (i.val+1)) →
      ∀ (a b : Fin (n+1) → ℝ), Monotone a → (∀ i : Fin n, b i.castSucc = a i.succ) →
      (∀ i, a i ≤ b i ∧ b i-a i ≤ Real.log (4/3)) →
      (∀ i : Fin n, cutoffTime r₀ (a i.succ) = (q (Fin.natAdd ℓ i)).radius^2) →
      b (Fin.last n) ≤ physicalNonlinearPointSplitTime u →
      let R := r₀*Real.exp u
      let hR := mul_pos hr₀ (Real.exp_pos u)
      ∀ [Fact (0 < (1:ℝ)/R)], 2*Real.sqrt α ≤ 1/R →
      let η := (r₀*Real.exp (b (Fin.last n)))/R
      screeningRadius r₀ a₀ (ℓ+n)/R ≤ η →
      let U := clampedScreeningInitial hB strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let μ := physicalScreeningProductLaw P L q
      let U' := physicalScreeningSuffixSection m hm U q
      let ρ (i : Fin (n+1)) := r₀*Real.exp (b i)
      (∀ i, c₀*L^(-(20:ℝ)) ≤ ρ i/R ∧ ρ i ≤ 1/2 ∧ 2*Real.pi*ρ i ≤ 1 ∧ 4*(α*(ρ i)^2) ≤ 1) →
      (∀ i : Fin (n+1), ∀ᵐ p ∂μ, physicalScreeningGapAt m hm (mul_pos hr₀ (Real.exp_pos (a i))) δ ((U' i).operator p)) →
      (∀ i : Fin (n+1), ∀ᵐ p ∂μ, ∀ v ∈ Icc (a i) (b i),
        physicalScreeningGapAt m hm (mul_pos hr₀ (Real.exp_pos v)) δ ((U' i).operator p)) →
      (∀ (i : Fin (n+1)),
        let h := Nat.add_le_add_left (Nat.le_of_lt_succ i.isLt) ℓ
        let q' := q ∘ Fin.castLE h
        let ν := physicalScreeningProductLaw P L q'
        let V := physicalScreeningOnProduct m hm U q'
        screeningScheduleInputReach q'+ε*φ.radius ≤ H₀*ρ i ∧
        ∀ v ∈ Ioc (a i) (b i), ∀ (x : UnitTorus) (t : ℝ), t ∈ Icc (roughThreshold strength L k₀) z₁ →
          ν (physicalRoughKernelGood (mul_pos hα (sq_pos_of_pos (mul_pos hr₀ (Real.exp_pos v))))
            (r₀*Real.exp v) t (ordinaryEffectivePath hm r₀ V.operator v) x)ᶜ ≤
              ENNReal.ofReal (A*Real.exp (-(c*L*t^2)))) →
      (∀ i : Fin n,
        let u := physicalStagePrefix q (Fin.natAdd ℓ i)
        let j := u (Fin.last (Fin.natAdd ℓ i).val)
        let ρ' := j.radius
        let ν := physicalScreeningProductLaw P L u
        let U₀ := physicalScreeningPrefixSection m hm U u
        let U₁ := physicalScreeningOnProduct m hm U u
        screeningScheduleInputReach u+ε*φ.radius ≤ H₀*ρ' ∧
        j.width = g*ρ' ∧ j.width ≤ 8 ∧ 0 < j.delta ∧
        (∀ x, physicalScreeningProductLaw P L (u ∘ Fin.castSucc)
          {ω | screeningEnergy m hm j (physicalScreeningOnProduct m hm U (u ∘ Fin.castSucc)) ω x <
            5*j.delta} ≤ ENNReal.ofReal (Real.exp (-(δrate*L)))) ∧
        (∀ᵐ ω ∂ν, physicalScreeningGapAt m hm j.radius_pos δ (U₀.operator ω)) ∧
        (∀ᵐ ω ∂ν, physicalScreeningGapAt m hm j.radius_pos δ (U₁.operator ω))) →
      ∀ y : UnitTorus,
        let hθ := mul_pos hα (sq_pos_of_pos hR)
        let V (i : Fin (n+1)) (v : ℝ) (p : Ω × (Fin (ℓ+n) → UnitTorusCandidate)) :=
          R^6*(physicalHeatSmoothedKernel hθ (ordinaryEffectivePath hm r₀ (U' i).operator v p) (0,y)).re
        let M := (1+|Real.log c₀|+20+|Real.log strength|+1/2)*(1+Real.log L)
        μ.real {p | 2*C*(((n:ℝ)+1)*M^4*(z/Real.sqrt L)*(1+Real.log L)^(2*k₀) +
          (D+48*Real.exp 1)*z^2*η^2*(1+|Real.log η|+|Real.log z|)^4)
          < |centeredKernelStatistic μ (V (Fin.last n) (b (Fin.last n))) p-
            centeredKernelStatistic μ (V 0 (a 0)) p|} ≤ ((n:ℝ)+1)*(8*Real.exp (-(J*L*z^2))) := by
  obtain ⟨B,hB,hTest⟩ := exists_physicalEarlyPointResidualTest_weighted_bound_at_clock hα
  obtain ⟨C,hC,hFlow⟩ := eventually_measure_physicalFrozenNonlinearIntervalTensorTest_rate (P := P)
    hm hδ hα hα' hc hA hz₁ hstrength hc₀ hJ hH₀
  obtain ⟨E,hE,hJump⟩ := eventually_measure_physicalOrdinaryStageJumpTest_rate (P := P)
    hm hδ hα hg hδrate hstrength hc₀ hJ hH₀
  obtain ⟨D,hD,hSum⟩ := exists_measure_physicalOrdinaryScreenedSuffixRemainder_le ha₀ hk₀ hc₀ hstrength
  let F₀ := (C+E)*B
  have hF₀ : 0 ≤ F₀ := by dsimp only [F₀]; positivity
  refine ⟨F₀,hF₀,D,hD,?_⟩
  filter_upwards [hFlow,hJump,eventually_ge_atTop (1:ℝ)] with L hFlow hJump hL
  intro ℓ n Binit ε r₀ z u hBinit hε hr₀ hz hzUpper hzLow hz₀z₁ counterterm q hQ
    a b ha hb hLen hCut hEarly R hR _ hPer η hAnchor U μ U' ρ hGeo hPost hWhole hBefore hAfter y hθ Y M
  letI : IsProbabilityMeasure μ := physicalScreeningProductLaw_isProbabilityMeasure P L q
  let qRel (i : Fin n) := (q (Fin.natAdd ℓ i)).radius/R
  let e (i : Fin (n+1)) := b i
  have hClock (i : Fin (n+1)) : e i ≤ physicalNonlinearPointSplitTime u := by
    by_cases hi : i.val = n
    · have hEq : i = Fin.last n := Fin.ext hi
      exact hEq ▸ hEarly
    · let j : Fin n := ⟨i.val,by omega⟩
      have hEq : i = j.castSucc := Fin.ext rfl
      change b i ≤ _
      rw [hEq,hb j]
      exact (ha (Nat.le_of_lt_succ j.succ.isLt)).trans ((hLen (Fin.last n)).1.trans hEarly)
  have hSmall (s : ℝ) (hs : s ≤ physicalNonlinearPointSplitTime u) : r₀*Real.exp s ≤ R :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hs.trans (physicalNonlinearPointSplitTime_lt u).le)) hr₀.le
  have hBoundβ (v : ℝ) (hv : v ≤ physicalNonlinearPointSplitTime u) :
      α*cutoffTime r₀ v ≤ α*R^2/2 := by
    have h := physicalNonlinearPoint_early_heat (r₀ := r₀) hα hv
    rwa [cutoffTime_eq_logRadius_sq r₀ u] at h
  let β := α*R^2/2
  let hβ : 0 < β := half_pos hθ
  let d (_ : Unit) := R^6
  let f (_ : Unit) := unitTorusRealHeatBump hβ 0
  let k (_ : Unit) := unitTorusRealHeatBump hβ y
  let s (_ : Unit) := β
  have hTest' (v : ℝ) (hv : v ≤ physicalNonlinearPointSplitTime u) (x y' : UnitTorus) :
      ‖physicalResidualTensorTest d f k s s (α*cutoffTime r₀ v) (x,y')‖ ≤ (B/R^2)*coarsePolynomialWeight R x :=
    hTest hr₀ hPer hv x y' y
  have hRatio (i : Fin n) : qRel i = ρ i.castSucc/R := by
    have h := hCut i
    rw [← hb i,cutoffTime_eq_logRadius_sq] at h
    have h' : (q (Fin.natAdd ℓ i)).radius = ρ i.castSucc := by
      exact le_antisymm ((sq_le_sq₀ (q (Fin.natAdd ℓ i)).radius_pos.le (mul_pos hr₀ (Real.exp_pos _)).le).mp h.ge)
        ((sq_le_sq₀ (mul_pos hr₀ (Real.exp_pos _)).le (q (Fin.natAdd ℓ i)).radius_pos.le).mp h.le)
    exact congrArg (· / R) h'
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hLog : 0 ≤ Real.log L := Real.log_nonneg hL
  have hPow₁ : 1 ≤ (1+Real.log L)^(2*k₀) := one_le_pow₀ (le_add_of_nonneg_right hLog)
  have hSubGap (i : Fin (n+1)) (v : ℝ) (hv : v ∈ Ioc (a i) (b i)) :
      let h := Nat.add_le_add_left (Nat.le_of_lt_succ i.isLt) ℓ
      let q' := q ∘ Fin.castLE h
      ∀ᵐ p ∂physicalScreeningProductLaw P L q',
        physicalScreeningGapAt m hm (mul_pos hr₀ (Real.exp_pos v)) δ
          ((physicalScreeningOnProduct m hm U q').operator p) := by
    intro h q'
    let G := physicalScreeningOnProduct m hm U q'
    let E := {ω | physicalScreeningGapAt m hm (mul_pos hr₀ (Real.exp_pos v)) δ (G.operator ω)}
    have hMP := measurePreserving_screeningPrefixView P L h q
    change E ∈ ae (physicalScreeningProductLaw P L q')
    rw [← hMP.map_eq,mem_ae_map_iff hMP.measurable.aemeasurable
      (measurableSet_physicalScreeningGapAt (δ := δ) hm (mul_pos hr₀ (Real.exp_pos v)) G)]
    exact (hWhole i).mono (fun ω hω ↦ by
      have h := hω v ⟨hv.1.le,hv.2⟩
      simpa only [U',physicalScreeningSuffixSection,physicalScreeningOnSchedulePrefix_operator,
        physicalScreeningPrefixOperator] using h)
  let T := nonlinearIncrementThreshold F₀ ((1+Real.log L)^(2*k₀)) L z
  let X (i : Fin (n+1)) (a b : ℝ) :=
    centeredKernelStatistic μ (physicalFrozenNonlinearIntervalTensorTest hm hr₀ hα (U' i) a b d f k s s)
  let Z (i : Fin n) :=
    centeredKernelStatistic μ (physicalOrdinaryStageJumpTest hm hα U q (Fin.natAdd ℓ i) d f k s s)
  have hT (i : Fin (n+1)) : μ.real {p | T (ρ i/R) < |X i (a i) (b i) p|} ≤
      4*Real.exp (-(J*L*z^2)) := by
    have h := hFlow (I := Unit) (Nat.add_le_add_left (Nat.le_of_lt_succ i.isLt) ℓ) hk₀ φ W hBinit hε hR hr₀
      hz hzUpper (hLen i).1 (hLen i).2 (hSmall (e i) (hClock i)) (hGeo i).2.1 (hGeo i).2.2.1 (hGeo i).2.2.2
      (hGeo i).1 hzLow hz₀z₁ counterterm q (hBefore i).1
      (hSubGap i) (hBefore i).2 d f k s s hB (fun v hv x y' ↦ hTest' v (hv.2.trans (hClock i)) x y')
    let W := 1+|Real.log (ρ i/R)|+|Real.log z|
    have hT' : C*B*(W^4*((z/Real.sqrt L)*(1+Real.log L)^(2*k₀)+z^2*(ρ i/R)^2)+z^2*(ρ i/R)^3) ≤ T (ρ i/R) := by
      apply mul_le_mul_of_nonneg_right
      · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hE) hB.le
      · positivity
    refine (measureReal_mono ?_).trans h
    intro p hp
    exact hT'.trans_lt hp
  have hZ (i : Fin n) : μ.real {p | T (qRel i) < |Z i p|} ≤ 4*Real.exp (-(J*L*z^2)) := by
    let j := Fin.natAdd ℓ i
    let q' := physicalStagePrefix q j
    let Q := q' (Fin.last j.val)
    have hQ' : Q = q j := congrArg q (Fin.ext rfl)
    have hρ' : Q.radius = ρ i.castSucc := by
      rw [hQ']
      apply (div_left_inj' hR.ne').mp
      exact hRatio i
    obtain ⟨hReach,hWidth,hSmall',hδ',hRare,hGap₀,hGap₁⟩ := hAfter i
    have hψ (x y' : UnitTorus) :
        ‖physicalResidualTensorTest d f k s s (α*Q.radius^2) (x,y')‖ ≤ (B/R^2)*coarsePolynomialWeight R x := by
      rw [hQ',← hCut i]
      exact hTest' (a i.succ) (by rw [← hb i]; exact hClock i.castSucc) x y'
    have h := hJump (I := Unit) hk₀ φ W hBinit hε hR hz hzUpper counterterm q j
      (by rw [hρ']; exact hSmall (e i.castSucc) (hClock i.castSucc))
      (by rw [hρ']; exact (hGeo i.castSucc).2.1)
      (by rw [hρ']; exact (hGeo i.castSucc).2.2.1)
      (by rw [hρ']; exact (hGeo i.castSucc).2.2.2)
      (by rw [hρ']; exact (hGeo i.castSucc).1)
      hzLow hReach hWidth hSmall' hδ' hRare hGap₀ hGap₁ d f k s s hB hψ
    let W := 1+|Real.log (qRel i)|+|Real.log z|
    have hW : 0 ≤ W := by dsimp only [W]; positivity
    have hqRel : 0 ≤ qRel i := div_nonneg (q (Fin.natAdd ℓ i)).radius_pos.le hR.le
    have hT' : E*B*(W^4*(z/Real.sqrt L+z^2*(qRel i)^2)+z^2*(qRel i)^3) ≤ T (qRel i) := by
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC) hB.le)
        (by positivity)).trans ?_
      apply mul_le_mul_of_nonneg_left ?_ hF₀
      refine add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) (by positivity)) _
      exact le_mul_of_one_le_right (by positivity) hPow₁
    have h' : μ.real {p | E*B*(W^4*(z/Real.sqrt L+z^2*(qRel i)^2)+z^2*(qRel i)^3) <
      |Z i p|} ≤ 4*Real.exp (-(J*L*z^2)) := by
      have hEq : Q.radius/R = qRel i := congrArg (· / R) (congrArg ScreeningRadius.radius hQ')
      change μ.real {p | E*B*((1+|Real.log (Q.radius/R)|+|Real.log z|)^4*
        (z/Real.sqrt L+z^2*(Q.radius/R)^2)+z^2*(Q.radius/R)^3) < |Z i p|} ≤
        4*Real.exp (-(J*L*z^2)) at h
      rwa [hEq] at h
    exact (measureReal_mono (fun p hp ↦ hT'.trans_lt hp)).trans h'
  have hη : η ≤ 1 := (div_le_one hR).2 (hSmall (e (Fin.last n)) (hClock (Fin.last n)))
  have hSum' := (hSum hm hr₀ hα (by linarith only [hα']) hδ hL hR hz hzUpper hF₀ hzLow
    U q hQ (μ := μ) a ha (hLen (Fin.last n)).1 hCut d f k s s
    (fun _ ↦ hBoundβ _ (hClock (Fin.last n))) (fun _ ↦ hBoundβ _ (hClock (Fin.last n)))
    (hGeo (Fin.last n)).1 hη hAnchor (fun i ↦ by
      change c₀*L^(-(20:ℝ)) ≤ qRel i
      rw [hRatio i]
      exact (hGeo i.castSucc).1)
    hPost (fun i ↦ by simpa only [hb i] using hWhole i.castSucc) (hWhole (Fin.last n))
    (fun i ↦ by
      change μ.real {p | T (qRel i) < |X i.castSucc (a i.castSucc) (a i.succ) p|} ≤ _
      rw [hRatio i,← hb i]
      exact hT i.castSucc) hZ (hT (Fin.last n))).2
  have hObs (i : Fin (n+1)) (v : ℝ) (p : Ω × (Fin (ℓ+n) → UnitTorusCandidate)) :
      centeredKernelStatistic μ (fun w ↦ physicalMixedHeatTensorFunctional d f k s s
        (fun _ ↦ hβ.le) (fun _ ↦ hβ.le) (ordinaryEffectivePath hm r₀ (U' i).operator v w)) p =
          centeredKernelStatistic μ (Y i v) p :=
    centered_physicalMixedHeatPoint_eq μ hθ (ordinaryEffectivePath hm r₀ (U' i).operator v) R 0 y p
  let bound := 2*F₀*(((n:ℝ)+1)*M^4*(z/Real.sqrt L)*(1+Real.log L)^(2*k₀) +
    (D+48*Real.exp 1)*z^2*η^2*(1+|Real.log η|+|Real.log z|)^4)
  let X' (i : Fin (n+1)) (v : ℝ) (p : Ω × (Fin (ℓ+n) → UnitTorusCandidate)) :=
    physicalMixedHeatTensorFunctional d f k s s (fun _ ↦ hβ.le) (fun _ ↦ hβ.le)
      (ordinaryEffectivePath hm r₀ (U' i).operator v p)
  change μ.real {p | bound < |centeredKernelStatistic μ (X' (Fin.last n) (b (Fin.last n))) p-
    centeredKernelStatistic μ (X' 0 (a 0)) p|} ≤ _ at hSum'
  have hEq : {p | bound < |centeredKernelStatistic μ (X' (Fin.last n) (b (Fin.last n))) p-
    centeredKernelStatistic μ (X' 0 (a 0)) p|} =
      {p | bound < |centeredKernelStatistic μ (Y (Fin.last n) (b (Fin.last n))) p-
        centeredKernelStatistic μ (Y 0 (a 0)) p|} := by
    ext p
    simp only [mem_setOf_eq]
    rw [show centeredKernelStatistic μ (X' (Fin.last n) (b (Fin.last n))) p =
          centeredKernelStatistic μ (Y (Fin.last n) (b (Fin.last n))) p from hObs _ _ _,
      show centeredKernelStatistic μ (X' 0 (a 0)) p = centeredKernelStatistic μ (Y 0 (a 0)) p from hObs _ _ _]
  rwa [hEq] at hSum'

end FixedMass
