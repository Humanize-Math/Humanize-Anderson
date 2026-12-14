import FixedMass.PhysicalTerminalMarkedHighZoomIntake
import FixedMass.PhysicalTerminalOrdinaryProbeMeanBands
import FixedMass.PhysicalRareStartCovarianceFromHistory
import FixedMass.PhysicalRareScreenedStartFraction

/-! The actual pre-jump high-zoom packet carries the ordinary mean bands
at each descending cut and the covariance at its screened start. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 9200000 in
set_option maxRecDepth 3500 in
theorem exists_physicalTerminalMarked_highZoom_readouts
    {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1/4) :
    ∃ B₀ : ℝ, 16 ≤ B₀ ∧
    ∀ {B : ℝ} (hBwidth : B₀ ≤ B) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {strength ν c a α D Sclip Aband z₁ K tailRate rareFloor Bmass : ℝ} {k₀ : ℕ}
      (hc : 0 < c) (ha : 1 < a) (hα : 0 < α) (hα' : α ≤ 1/4) (hD : 0 < D)
      (hStep : a^2 ≤ 1+δ/2) (hSize : D*c^2 ≤ 1/8) (hStrength : 0 < strength)
      (hCrit : strength < lambdaCritical) (hBmass : (discriminant strength)⁻¹ < Bmass)
      (hRate : 0 < rareFloor) (hTailRate : 0 < tailRate) (hk₀ : 1 ≤ k₀)
      (hS : 0 ≤ Sclip) (hAband : 0 ≤ Aband) (hz₁ : 0 < z₁) (hK : 1 ≤ K)
      (e₃ : Fin 3 × Bool ≃ Fin ((2*3-1)+1)) (e₄ : Fin 4 × Bool ≃ Fin ((2*4-1)+1))
      (tailConstant weakLower weakRate : ℝ → ℝ)
      (momentBefore momentJump : ℝ → ℝ → ℕ → ℝ → Prop),
    let I (ε : ℝ) := {C : ℝ // 0 < ε ∧ |C| * (c*ε)^2 ≤ Sclip*(coupling strength ε)^2}
    let N (ε : ℝ) := screeningCount (c*ε) a (terminalPhysicalRadius ε)
    let q (ε : ℝ) (hε : 0 < ε) :=
      geometricScreeningSteps (rFinal := terminalPhysicalRadius ε) (mul_pos hc hε) ha B δ
    let s (ε : ℝ) := physicalTerminalShootingClock a (terminalPhysicalClock c ε)
    let data (ε : ℝ) (p : I ε) := physicalContinuationData P (logCutoff ε) m hm
      (mul_pos hc p.2.1) hα hD.le strength ε (φ.sample W ε) (φ.measurable_sample W ε)
      (q ε p.2.1) (s ε) (unitTorusConstantDomain : UnitTorusL2) Aband (tailConstant ε)
      (roughThreshold strength (logCutoff ε) k₀) z₁ (weakLower ε) (weakRate ε)
      (physicalTerminalGeometricRareRate strength ν c a ε) (momentBefore ε p.1) (momentJump ε p.1) p.1
    let J (ε : ℝ) := Σ p : I ε, PhysicalMarkedContinuationObservation (data ε p) (N ε)
    ∀ (ε : ℕ → ℝ) (j : ∀ n, J (ε n)),
    let C (n : ℕ) := (j n).1.1
    let hε (n : ℕ) := (j n).1.2.1
    let i (n : ℕ) : Fin (N (ε n)) := ⟨(j n).2.stage,(j n).2.stage_lt⟩
    let qFull (n : ℕ) := q (ε n) (hε n)
    let U₀ (n : ℕ) := clampedScreeningInitial hD.le strength (ε n) (C n) (φ.sample W (ε n)) (φ.measurable_sample W (ε n))
    let r (n : ℕ) := (qFull n (i n)).radius
    (hCutoff : Tendsto ε atTop cutoffFilter) → (hε₁ : ∀ n, ε n < 1) →
    (∀ᶠ n in atTop, weakLower (ε n) ≤ K*roughThreshold strength (logCutoff (ε n)) k₀ ∧
      tailRate ≤ tailConstant (ε n) ∧ tailRate ≤ weakRate (ε n) ∧
      ∀ p < N (ε n), rareFloor ≤ physicalTerminalGeometricRareRate strength ν c a (ε n) p) →
    (∀ᶠ n in atTop, let d := data (ε n) (j n).1;
      d.StrictRough (d.tailBefore 0 0) ∧
      ∀ p ≤ N (ε n), d.History p → d.Rough (d.tailBefore p 0) → ∀ v ∈ Icc (0:ℝ) 1, d.weakBefore p v) →
    ∀ {tLim : ℝ}, tLim ∈ Icc 0 1 →
    Tendsto (fun n ↦ scaleFraction (ε n) c (r n)) atTop (𝓝 tLim) →
    ∀ f : PhysicalMarkedHighZoomClock c a α ε qFull i,
    let ε' := ε ∘ f.θ
    let L' (n : ℕ) := logCutoff (ε' n)
    let r₀ (n : ℕ) := c*ε' n
    let ρ (n : ℕ) := (L' n)^(-(20:ℝ))*(r₀ n*Real.exp (f.T n))
    let hρ (n : ℕ) := mul_pos
      (Real.rpow_pos_of_pos (logCutoff_pos (hε (f.θ n)) (hε₁ (f.θ n))) _)
      (mul_pos (mul_pos hc (hε (f.θ n))) (Real.exp_pos (f.T n)))
    let qStart (n : ℕ) := f.qHead n ∘ Fin.castLE (f.headStart_lt n).le
    let μ (n : ℕ) := physicalScreeningProductLaw P (L' n) (qStart n)
    let V (n : ℕ) := effectivePotential (cutoffGreen m ((ρ n)^2) hm (pow_pos (hρ n) 2)) ∘
      (physicalScreeningOnProduct m hm (U₀ (f.θ n)) (qStart n)).operator
    let Y (n : ℕ) w := kernelPair (V n w) (torusOperatorFourierBasis 1 0) (torusOperatorFourierBasis 1 0)
    (f.mode=true → Tendsto (fun n ↦ (L' n:ℂ)*physicalTestedCovariance (μ n) (Y n) (Y n))
      atTop (𝓝 (varianceFlow strength tLim : ℂ))) ∧
    (∃ (A₀ D₀ : ℕ → ℝ), Tendsto A₀ atTop (𝓝 0) ∧ Tendsto D₀ atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ k,
      let qCut := f.qHead n ∘ Fin.castLE (Nat.sub_le (i (f.θ n)).val k)
      let νCut := physicalScreeningProductLaw P (L' n) qCut
      let b := Real.exp (f.stop k n)*r₀ n
      let hb := mul_pos (Real.exp_pos (f.stop k n)) (mul_pos hc (hε (f.θ n)))
      let VCut := effectivePotential (cutoffGreen m (b^2) hm (pow_pos hb 2)) ∘
        (physicalScreeningValidOnProduct hm (U₀ (f.θ n)) qCut).operator
      let FCut := physicalRelativeCumulant νCut (mul_pos hα (sq_pos_of_pos hb)) (fun _ : Fin 1 ↦ VCut)
        physicalMeanEndpointOrder
      |physicalNormalizedMean P (L' n) m hm (r₀ n) hD.le strength (ε' n)
        (φ.sample W (ε' n)) (φ.measurable_sample W (ε' n)) qCut
        (unitTorusConstantDomain : UnitTorusL2) (C (f.θ n),f.stop k n)| ≤ A₀ n ∧
      ordinaryCumulantNorm 1 b (removeCumulantDiagonal (α*b^2) FCut) ≤ D₀ n) := by
  obtain ⟨Bmean,hBmean,hMean⟩ := exists_physicalTerminalOrdinary_probe_mean_bands_of_continuation hm hδ hδsmall
  obtain ⟨Bcov,hBcov,hCov⟩ := exists_geometric_screenedStart_covariance_of_history hm hδ hδsmall
  refine ⟨max Bmean Bcov,hBmean.trans (le_max_left _ _),?_⟩
  intro B hBwidth Ω _ P _ φ W strength ν c a α D Sclip Aband z₁ K tailRate rareFloor Bmass k₀
    hc ha hα hα' hD hStep hSize hStrength hCrit hBmass hRate hTailRate hk₀ hS hAband hz₁ hK e₃ e₄
    tailConstant weakLower weakRate momentBefore momentJump I N q s data J
    ε j C hε i qFull U₀ r hCutoff hε₁ hPar hHistory tLim htLim hFraction f
    ε' L' r₀ ρ hρ qStart μ V Y
  have hBmean' : Bmean ≤ B := (le_max_left _ _).trans hBwidth
  have hBcov' : Bcov ≤ B := (le_max_right _ _).trans hBwidth
  have hB : 0 ≤ B := ((by norm_num : (0:ℝ) ≤ 16).trans hBmean).trans hBmean'
  let ζ (n : ℕ) := roughThreshold strength (logCutoff (ε n)) k₀
  let d (n : ℕ) := data (ε n) (j n).1
  let t (j : ℕ) := (j:ℝ)*Real.log a
  let T (n : ℕ) := physicalMarkedObservationTime a (i n).val
  let u (n : ℕ) : ℝ := 1
  let rareRate (n : ℕ) := physicalTerminalGeometricRareRate strength ν c a (ε n)
  have hR (n : ℕ) : r n = c*ε n*Real.exp (T n) := physicalMarkedObservation_radius_eq (mul_pos hc (hε n)) ha (i n)
  have hPar' : ∀ᶠ n in atTop, |C n| * (c*ε n)^2 ≤ Sclip*(coupling strength (ε n))^2 ∧
      ζ n ≤ ζ n ∧ z₁ ≤ z₁ ∧ weakLower (ε n) ≤ K*ζ n ∧ tailRate ≤ tailConstant (ε n) ∧
      tailRate ≤ weakRate (ε n) ∧ ∀ p < N (ε n), rareFloor ≤ rareRate n p :=
    hPar.mono fun n hn ↦ ⟨(j n).1.2.2,le_rfl,le_rfl,hn⟩
  have hHistory' : ∀ᶠ n in atTop, (d n).StrictRough ((d n).tailBefore 0 0) ∧
      (∀ p ≤ N (ε n), (d n).History p → (d n).Rough ((d n).tailBefore p 0) →
        ∀ v ∈ Icc (0:ℝ) 1, (d n).weakBefore p v) ∧
      (d n).History (i n).val ∧ (d n).MeanPrefix (i n).val (u n) :=
    hHistory.mono fun n hn ↦ ⟨hn.1,hn.2,(j n).2.history,(j n).2.meanPrefix⟩
  have hGeom := hCutoff.eventually (eventually_physicalTerminalSchedule_geometry φ hc ha hα hδ hB hStep)
  have hT : ∀ᶠ n in atTop, s (ε n) (i n).val+
      (s (ε n) ((i n).val+1)-s (ε n) (i n).val)*u n = T n := by
    filter_upwards [hGeom] with n hGeometry
    obtain ⟨_,_,_,_,_,_,_,_,_,hN,_⟩ := hGeometry (hε n)
    have hClock := physicalTerminalShootingClock_eq_at_prefix ha.le hN (i n).isLt
    change s (ε n) ((i n).val+1) = T n at hClock
    dsimp only [u]
    rw [mul_one,add_sub_cancel,hClock]
  have hθ := f.strictMono.tendsto_atTop
  constructor
  · intro hTrue
    have hMode : ∀ n, 0 ≤ f.T n-20*Real.log (L' n) ∧ f.start n=f.T n-20*Real.log (L' n) ∧
        r₀ n*Real.exp (f.start n)=ρ n := by
      simpa only [hTrue,if_true] using f.start_mode
    have hRBound : ∀ᶠ n in atTop, r₀ n*Real.exp (f.T n) ≤ terminalPhysicalRadius (ε' n) := by
      filter_upwards [hθ.eventually hGeom] with n hGeometry
      change c*ε (f.θ n)*Real.exp (T (f.θ n)) ≤ terminalPhysicalRadius (ε (f.θ n))
      rw [← hR (f.θ n)]
      exact geometricScreeningSteps_radius_upper (mul_pos hc (hε (f.θ n))) ha (hGeometry (hε (f.θ n))).1 (i (f.θ n))
    have hFracObserved : Tendsto (fun n ↦ scaleFraction (ε' n) c (r₀ n*Real.exp (f.T n))) atTop (𝓝 tLim) :=
      (hFraction.comp hθ).congr fun n ↦ congrArg (scaleFraction (ε' n) c) (hR (f.θ n))
    have hFrac := physicalRare_screenedStart_fraction_of_observed_scale hc ε' f.T f.start
      (fun n ↦ hε (f.θ n)) (hCutoff.comp hθ) hRBound (.of_forall fun n ↦ (hMode n).2.1) hFracObserved
    let head := f.headStart
    let uHead (n : ℕ) := (f.start n-t (head n))/Real.log a
    have hHead (n : ℕ) : head n ≤ N (ε' n) := (f.headStart_lt n).le.trans (i (f.θ n)).isLt.le
    have hU (n : ℕ) : uHead n ∈ Icc (0:ℝ) 1 := by
      have hh := (f.start_mem n).2.2.2
      have hℓ : t (head n+1)-t (head n) = Real.log a := by
        dsimp only [t]
        push_cast
        ring
      exact ⟨div_nonneg (sub_nonneg.mpr hh.1) (Real.log_pos ha).le,
        (div_le_one (Real.log_pos ha)).2 ((sub_le_sub_right hh.2.le _).trans_eq hℓ)⟩
    have hUeq : ∀ᶠ n in atTop, f.start n = s (ε' n) (head n)+
        (s (ε' n) (head n+1)-s (ε' n) (head n))*uHead n := by
      filter_upwards [hθ.eventually hGeom] with n hGeometry
      obtain ⟨_,_,_,_,_,_,_,_,_,hN,_⟩ := hGeometry (hε (f.θ n))
      have hL := physicalTerminalShootingClock_eq_at_prefix ha.le hN (hHead n)
      have hR := physicalTerminalShootingClock_eq_at_prefix ha.le hN
        ((f.headStart_lt n).trans_le (i (f.θ n)).isLt.le)
      change s (ε' n) (head n) = t (head n) at hL
      change s (ε' n) (head n+1) = t (head n+1) at hR
      rw [hL,hR]
      dsimp only [t,uHead]
      push_cast
      field_simp [(Real.log_pos ha).ne']
      <;> ring
    have hDataHead : ∀ᶠ n in atTop, |C (f.θ n)| * (r₀ n)^2 ≤ Sclip*(coupling strength (ε' n))^2 ∧
        ζ (f.θ n) ≤ ζ (f.θ n) ∧ roughThreshold strength (L' n) (k₀+1) ≤ z₁ ∧
        weakLower (ε' n) ≤ K*ζ (f.θ n) ∧ tailRate ≤ tailConstant (ε' n) ∧ tailRate ≤ weakRate (ε' n) ∧
        (∀ p < N (ε' n), rareFloor ≤ rareRate (f.θ n) p) ∧
        (d (f.θ n)).StrictRough ((d (f.θ n)).tailBefore 0 0) ∧
        (∀ p ≤ head n, (d (f.θ n)).History p → (d (f.θ n)).Rough ((d (f.θ n)).tailBefore p 0) →
          ∀ v ∈ Icc (0:ℝ) 1, (d (f.θ n)).weakBefore p v) ∧
        (d (f.θ n)).History (head n) ∧ (d (f.θ n)).MeanPrefix (head n) (uHead n) := by
      filter_upwards [hθ.eventually hPar',hθ.eventually hHistory',
        (hCutoff.comp hθ).eventually (eventually_physicalOrdinary_rgThreshold_covers hStrength.le hz₁ K k₀)]
        with n hp hh hZ
      have hHist : (d (f.θ n)).History (head n) := fun p hp ↦ hh.2.2.1 p (hp.trans_le (f.headStart_lt n).le)
      have hMean' := ContinuationData.meanPrefix_mono
        (ContinuationData.meanPrefix_earlier hh.2.2.2 (f.headStart_lt n)) (hU n).2
      exact ⟨hp.1,hp.2.1,hZ.2.2,hp.2.2.2.1,hp.2.2.2.2.1,hp.2.2.2.2.2.1,
        hp.2.2.2.2.2.2,hh.1,fun p hp ↦ hh.2.1 p (hp.trans (hHead n)),hHist,hMean'⟩
    have hCov' := hCov hBcov' φ W (K := K) (Aclip := Sclip) (Aband := Aband) hc ha hα hα' hD hStep hSize
      hRate hTailRate hStrength hCrit hBmass hS hAband htLim.2 hk₀ e₃ e₄
      ε' (C ∘ f.θ) ρ f.start uHead (fun n ↦ hε (f.θ n)) (hCutoff.comp hθ) hρ hFrac.1 head
      (tailConstant ∘ ε') (ζ ∘ f.θ) (fun _ ↦ z₁) (weakLower ∘ ε') (weakRate ∘ ε') (rareRate ∘ f.θ)
      (fun n ↦ momentBefore (ε' n) (C (f.θ n))) (fun n ↦ momentJump (ε' n) (C (f.θ n))) hHead
      (by filter_upwards [hFrac.2,hUeq] with n hn heq
          exact ⟨(hMode n).2.2,hn,(f.start_mem n).2.2.2.1,heq,hU n⟩) hDataHead
    refine hCov'.congr fun n ↦ ?_
    have hQ : qFull (f.θ n) ∘ Fin.castLE (hHead n) = qStart n := by
      funext p
      exact congrArg (qFull (f.θ n)) (Fin.ext rfl)
    let M (p : Fin (head n) → ScreeningRadius) := physicalScreeningProductLaw P (L' n) p
    let X (p : Fin (head n) → ScreeningRadius) w := kernelPair
      (effectivePotential (cutoffGreen m ((ρ n)^2) hm (pow_pos (hρ n) 2))
        ((physicalScreeningOnProduct m hm (U₀ (f.θ n)) p).operator w))
      (torusOperatorFourierBasis 1 0) (torusOperatorFourierBasis 1 0)
    let F (p : Fin (head n) → ScreeningRadius) := (L' n:ℂ)*physicalTestedCovariance (M p) (X p) (X p)
    change F (qFull (f.θ n) ∘ Fin.castLE (hHead n)) = F (qStart n)
    exact congrArg F hQ
  · obtain ⟨A₀,D₀,hA₀,hD₀,hBands⟩ := hMean hBmean' φ W hc ha hα hα' hD hStep hSize hStrength hCrit
      hBmass hRate hTailRate hk₀ hS hAband hz₁ hK e₃ e₄ ε C u (fun n ↦ (i n).val)
      hε hCutoff (tailConstant ∘ ε) ζ (fun _ ↦ z₁) (weakLower ∘ ε) (weakRate ∘ ε) rareRate
      (fun n ↦ momentBefore (ε n) (C n)) (fun n ↦ momentJump (ε n) (C n)) (fun n ↦ (i n).isLt.le)
      (fun _ ↦ ⟨zero_le_one,le_rfl⟩) hPar' hHistory'
    refine ⟨A₀ ∘ f.θ,D₀ ∘ f.θ,hA₀.comp hθ,hD₀.comp hθ,?_⟩
    filter_upwards [hθ.eventually hBands,hθ.eventually hT] with n hn hTime k
    have hStop := f.stop_mem k n
    change f.stop k n ∈ Icc ((f.cut k n:ℝ)*Real.log a)
      (if f.cut k n=(i (f.θ n)).val then T (f.θ n) else ((f.cut k n+1:ℕ):ℝ)*Real.log a) at hStop
    rw [← hTime] at hStop
    exact hn (f.cut k n) (Nat.sub_le _ _) (f.stop k n) hStop

end FixedMass

