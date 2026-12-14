import FixedMass.PhysicalRareStartCovariance
import FixedMass.PhysicalTerminalOrdinaryEarlierWeakCutoff

/-! The screened start covariance is read from the same reached
geometric prefix, including the final partial clock interval. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass ENNReal Interval Topology

noncomputable section
namespace FixedMass

local instance physicalRareStartCovarianceFromHistoryFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 6300000 in
set_option maxRecDepth 3200 in
theorem exists_geometric_screenedStart_covariance_of_history
    {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1/4) :
    ∃ B₀ : ℝ, 16 ≤ B₀ ∧
      ∀ {B : ℝ} (hBwidth : B₀ ≤ B) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {c a α Bclamp rate tailRate strength Bmass K Aclip Aband tLim : ℝ} {k₀ : ℕ}
      (hc : 0 < c) (ha : 1 < a) (hα : 0 < α) (hα' : α ≤ 1/4) (hClamp : 0 < Bclamp)
      (hStep : a^2 ≤ 1+δ/2) (hSize : Bclamp*c^2 ≤ 1/8) (hRate : 0 < rate) (hTailRate : 0 < tailRate)
      (hStrength : 0 < strength) (hCrit : strength < lambdaCritical) (hBmass : (discriminant strength)⁻¹ < Bmass)
      (hClip : 0 ≤ Aclip) (hBand : 0 ≤ Aband) (hLim : tLim ≤ 1) (hk₀ : 1 ≤ k₀)
      (e₃ : Fin 3 × Bool ≃ Fin ((2*3-1)+1)) (e₄ : Fin 4 × Bool ≃ Fin ((2*4-1)+1)),
      ∀ {I : Type} {l : Filter I} (ε C ρ v u : I → ℝ)
      (hε : ∀ i, 0 < ε i) (hεlim : Tendsto ε l cutoffFilter) (hρ : ∀ i, 0 < ρ i)
      (hClock : Tendsto (fun i => v i/logCutoff (ε i)) l (𝓝 tLim))
      (k : I → ℕ) (tailConstant zMin zMax weakLower weakRate : I → ℝ)
      (rareRate : I → ℕ → ℝ) (momentBefore momentJump : I → ℕ → ℝ → Prop),
      let r₀ (i : I) := c*ε i
      let h₀ (i : I) := mul_pos hc (hε i)
      let L (i : I) := logCutoff (ε i)
      let R (i : I) := terminalPhysicalRadius (ε i)
      let S (i : I) := terminalPhysicalClock c (ε i)
      let t := fun j : ℕ => (j:ℝ)*Real.log a
      let s (i : I) := physicalTerminalShootingClock a (S i)
      let N (i : I) := screeningCount (r₀ i) a (R i)
      let q (i : I) := geometricScreeningSteps (rFinal := R i) (h₀ i) ha B δ
      ∀ (hStart : ∀ i, k i ≤ N i),
      let qStart (i : I) := q i ∘ Fin.castLE (hStart i)
      let μ (i : I) := physicalScreeningProductLaw P (L i) (qStart i)
      let init (i : I) := clampedScreeningInitial hClamp.le strength (ε i) (C i)
        (φ.sample W (ε i)) (φ.measurable_sample W (ε i))
      let U (i : I) := physicalScreeningOnProduct m hm (init i) (qStart i)
      let V (i : I) := effectivePotential (cutoffGreen m ((ρ i)^2) hm (pow_pos (hρ i) 2)) ∘ (U i).operator
      let X (i : I) p := kernelPair (V i p) (torusOperatorFourierBasis 1 0) (torusOperatorFourierBasis 1 0)
      let ζ (i : I) := roughThreshold strength (L i) k₀
      let ζRG (i : I) := roughThreshold strength (L i) (k₀+1)
      let d (i : I) := physicalContinuationData P (L i) m hm (h₀ i) hα hClamp.le strength (ε i)
        (φ.sample W (ε i)) (φ.measurable_sample W (ε i)) (q i) (s i) (unitTorusConstantDomain : UnitTorusL2)
        Aband (tailConstant i) (zMin i) (zMax i) (weakLower i) (weakRate i) (rareRate i) (momentBefore i) (momentJump i) (C i)
      (∀ᶠ i in l, r₀ i*Real.exp (v i) = ρ i ∧ v i ≤ L i ∧ t (k i) ≤ v i ∧
        v i = s i (k i)+(s i (k i+1)-s i (k i))*u i ∧ u i ∈ Icc (0:ℝ) 1) →
      (∀ᶠ i in l, |C i| * (r₀ i)^2 ≤ Aclip*(coupling strength (ε i))^2 ∧
        zMin i ≤ ζ i ∧ ζRG i ≤ zMax i ∧ weakLower i ≤ K*ζ i ∧
        tailRate ≤ tailConstant i ∧ tailRate ≤ weakRate i ∧ (∀ j < N i, rate ≤ rareRate i j) ∧
        (d i).StrictRough ((d i).tailBefore 0 0) ∧
        (∀ j ≤ k i, (d i).History j → (d i).Rough ((d i).tailBefore j 0) →
          ∀ w ∈ Icc (0:ℝ) 1, (d i).weakBefore j w) ∧ (d i).History (k i) ∧ (d i).MeanPrefix (k i) (u i)) →
      Tendsto (fun i => (L i : ℂ)*physicalTestedCovariance (μ i) (X i) (X i)) l (𝓝 (varianceFlow strength tLim : ℂ)) := by
  obtain ⟨B₀,hB₀,hOrd⟩ := exists_eventually_physicalTerminalOrdinaryEarlier_control_on_prefix_weak_cutoff hm hδ hδsmall
  refine ⟨B₀,hB₀,?_⟩
  intro B hBwidth Ω _ P _ φ W c a α Bclamp rate tailRate strength Bmass K Aclip Aband tLim k₀
    hc ha hα hα' hClamp hStep hSize hRate hTailRate hStrength hCrit hBmass hClip hBand hLim hk₀ e₃ e₄
    I l ε C ρ v u hε hεlim hρ hClock k tailConstant zMin zMax weakLower weakRate rareRate momentBefore momentJump
    r₀ h₀ L R S t s N q hStart qStart μ init U V X ζ ζRG d hReached hData
  obtain ⟨j₀,D,E,_,hE,hOrd'⟩ := hOrd hBwidth φ W (K := K) hc ha hα hα' hClamp hStep hSize hRate hTailRate
    hStrength hCrit hBmass hk₀ e₃ e₄ hClip hBand
  have hL : Tendsto L l atTop := tendsto_logCutoff_atTop.comp hεlim
  have hR : Tendsto R l (𝓝 0) := tendsto_terminalPhysicalRadius_zero.comp hεlim
  have hBmass' : 0 ≤ Bmass := (inv_nonneg.mpr (discriminant_pos hStrength hCrit).le).trans hBmass.le
  let Uv (i : I) := physicalScreeningValidOnProduct hm (init i) (qStart i)
  let ht (i : I) := mul_pos hα (sq_pos_of_pos (hρ i))
  have hPhysical : ∀ᶠ i in l,
      (v i ≤ L i ∧ r₀ i*Real.exp (v i) = ρ i ∧ ∀ ω, physicalScreeningGapAt m hm (hρ i) δ ((Uv i).operator ω)) ∧
      ‖physicalArityFullMass (μ i) (ht i) (ordinaryEffectivePath hm (r₀ i) (U i).operator (v i)) 2-
          (covarianceClockReference strength (L i) (v i):ℂ)‖ ≤
        E*covarianceClockErrorRate strength (2*j₀) (L i) (R i)*
          Real.exp ((2*rgCoefficient*(Bmass*(strength/Real.sqrt (L i))^2))*v i) := by
    filter_upwards [hεlim.eventually hOrd',hReached,hData] with i hOrd' hReached hData
    obtain ⟨hRad,hVL,hLo,hAff,hUi⟩ := hReached
    obtain ⟨hClip',hzMin,hzMax,hWeakLower,hTail,hWeakRate,hRare,hInitial,hWeak,hHist,hMean⟩ := hData
    have hMem : v i ∈ Icc (t (k i)) (s i (k i)+(s i (k i+1)-s i (k i))*u i) := ⟨hLo,hAff.le⟩
    have hRead := hOrd' (hε i) (C i) hClip' (tailConstant i) (zMin i) (zMax i) (weakLower i) (weakRate i)
      (rareRate i) (momentBefore i) (momentJump i) hzMin hzMax hWeakLower hTail hWeakRate hRare hInitial
      (k i) (hStart i) (u i) hUi hWeak hHist hMean (k i) le_rfl (v i) (by simpa only [if_pos rfl] using hMem)
    let Q := physicalScreeningPrefixes (q i) ⟨r₀ i,h₀ i,B*r₀ i,δ⟩
    have hCut : Q (k i) = qStart i := physicalScreeningPrefixes_of_le (q i) _ (hStart i)
    let F (b : {x : ℝ // 0 < x}) : Prop :=
      (∀ ω, physicalScreeningGapAt m hm b.property δ ((Uv i).operator ω)) ∧
      ‖physicalArityFullMass (μ i) (mul_pos hα (sq_pos_of_pos b.property))
          (ordinaryEffectivePath hm (r₀ i) (U i).operator (v i)) 2-
          (covarianceClockReference strength (L i) (v i):ℂ)‖ ≤
        E*covarianceClockErrorRate strength (2*j₀) (L i) (R i)*
          Real.exp ((2*rgCoefficient*(Bmass*(strength/Real.sqrt (L i))^2))*v i)
    have hAt : F ⟨Real.exp (v i)*r₀ i,mul_pos (Real.exp_pos _) (h₀ i)⟩ := by
      have hGap := hRead.1
      have hBound := hRead.2.2.2.2
      change (∀ ω, physicalScreeningGapAt m hm (mul_pos (Real.exp_pos (v i)) (h₀ i)) δ
        ((physicalScreeningValidOnProduct hm (init i) (Q (k i))).operator ω)) at hGap
      change ‖physicalArityFullMass (physicalScreeningProductLaw P (L i) (Q (k i)))
          (mul_pos hα (sq_pos_of_pos (mul_pos (Real.exp_pos (v i)) (h₀ i))))
          (ordinaryEffectivePath hm (r₀ i) (physicalScreeningOnProduct m hm (init i) (Q (k i))).operator (v i)) 2-
          (covarianceClockReference strength (L i) (v i):ℂ)‖ ≤
        E*covarianceClockErrorRate strength (2*j₀) (L i) (R i)*
          Real.exp ((2*rgCoefficient*(Bmass*(strength/Real.sqrt (L i))^2))*v i) at hBound
      rw [hCut] at hGap hBound
      exact ⟨hGap,hBound⟩
    have hRadii : (⟨Real.exp (v i)*r₀ i,mul_pos (Real.exp_pos _) (h₀ i)⟩ : {x : ℝ // 0 < x}) =
        ⟨ρ i,hρ i⟩ := Subtype.ext ((mul_comm _ _).trans hRad)
    have h := (congrArg F hRadii).mp hAt
    exact ⟨⟨hVL,hRad,h.1⟩,h.2⟩
  exact tendsto_physicalRareScreenedPrefix_covariance_of_clock hm hδ hα hStrength hCrit hLim hE hBmass' (2*j₀)
    L r₀ ρ R v h₀ hρ hL hR hClock k qStart init (hPhysical.mono fun _ h => h.1) (hPhysical.mono fun _ h => h.2)

end FixedMass
