import FixedMass.PhysicalTerminalOrdinaryEarlierWeakCutoff
import FixedMass.PhysicalCouplingLogRates
import FixedMass.PhysicalThirdDefectCutoffRadius

/-! The reached physical prefix supplies the decaying projected mean
bounds at each earlier observation in the rare weighted comparison. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 5600000 in
set_option maxRecDepth 3500 in
theorem exists_physicalTerminalOrdinary_probe_mean_bands_of_continuation
    {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1/4) :
    ∃ B₀ : ℝ, 16 ≤ B₀ ∧
    ∀ {B : ℝ} (hBwidth : B₀ ≤ B) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {c a α A d strength S Aband z₁ K tailRate Bmass : ℝ} {k₀ : ℕ}
      (hc : 0 < c) (ha : 1 < a) (hα : 0 < α) (hα' : α ≤ 1/4) (hA : 0 < A)
      (hStep : a^2 ≤ 1+δ/2) (hSize : A*c^2 ≤ 1/8) (hStrength : 0 < strength)
      (hCrit : strength < lambdaCritical) (hBmass : (discriminant strength)⁻¹ < Bmass)
      (hd : 0 < d) (hTailRate : 0 < tailRate) (hk₀ : 1 ≤ k₀)
      (hS : 0 ≤ S) (hAband : 0 ≤ Aband) (hz₁ : 0 < z₁) (hK : 1 ≤ K)
      (e₃ : Fin 3 × Bool ≃ Fin ((2*3-1)+1)) (e₄ : Fin 4 × Bool ≃ Fin ((2*4-1)+1)),
    ∀ {I : Type*} {l : Filter I} (ε C u : I → ℝ) (i : I → ℕ)
      (hε : ∀ k, 0 < ε k) (hCutoff : Tendsto ε l cutoffFilter)
      (tailConstant zMin zMax weakLower weakRate : I → ℝ) (rareRate : I → ℕ → ℝ)
      (momentBefore momentJump : I → ℕ → ℝ → Prop),
    let L (k : I) := logCutoff (ε k)
    let ζ (k : I) := roughThreshold strength (L k) k₀
    let r₀ (k : I) := c*ε k
    let hr₀ (k : I) := mul_pos hc (hε k)
    let n (k : I) := screeningCount (r₀ k) a (terminalPhysicalRadius (ε k))
    let q (k : I) := geometricScreeningSteps (rFinal := terminalPhysicalRadius (ε k)) (hr₀ k) ha B δ
    let s (k : I) := physicalTerminalShootingClock a (terminalPhysicalClock c (ε k))
    let data (k : I) := physicalContinuationData P (L k) m hm (hr₀ k) hα hA.le strength (ε k)
      (φ.sample W (ε k)) (φ.measurable_sample W (ε k)) (q k) (s k) (unitTorusConstantDomain : UnitTorusL2)
        Aband (tailConstant k) (zMin k) (zMax k) (weakLower k) (weakRate k) (rareRate k)
        (momentBefore k) (momentJump k) (C k)
    ∀ (hi : ∀ k, i k ≤ n k), (∀ k, u k ∈ Icc (0:ℝ) 1) →
    let T (k : I) := s k (i k)+(s k (i k+1)-s k (i k))*u k
    let U (k : I) := clampedScreeningInitial hA.le strength (ε k) (C k) (φ.sample W (ε k)) (φ.measurable_sample W (ε k))
    (∀ᶠ k in l, |C k| * (r₀ k)^2 ≤ S*(coupling strength (ε k))^2 ∧
      zMin k ≤ ζ k ∧ z₁ ≤ zMax k ∧ weakLower k ≤ K*ζ k ∧
      tailRate ≤ tailConstant k ∧ tailRate ≤ weakRate k ∧ (∀ j < n k, d ≤ rareRate k j)) →
    (∀ᶠ k in l, (data k).StrictRough ((data k).tailBefore 0 0) ∧
      (∀ j ≤ n k, (data k).History j → (data k).Rough ((data k).tailBefore j 0) →
        ∀ w ∈ Icc (0:ℝ) 1, (data k).weakBefore j w) ∧
      (data k).History (i k) ∧ (data k).MeanPrefix (i k) (u k)) →
    ∃ (A₀ D₀ : I → ℝ), Tendsto A₀ l (𝓝 0) ∧ Tendsto D₀ l (𝓝 0) ∧
      ∀ᶠ k in l, ∀ j (hj : j ≤ i k), ∀ v ∈ Icc ((j:ℝ)*Real.log a)
        (if j=i k then T k else ((j+1:ℕ):ℝ)*Real.log a),
        let q₀ := (q k ∘ Fin.castLE (hi k)) ∘ Fin.castLE hj
        let μ := physicalScreeningProductLaw P (L k) q₀
        let b := Real.exp v*r₀ k
        let hb := mul_pos (Real.exp_pos v) (hr₀ k)
        let V := effectivePotential (cutoffGreen m (b^2) hm (pow_pos hb 2)) ∘
          (physicalScreeningValidOnProduct hm (U k) q₀).operator
        let F := physicalRelativeCumulant μ (mul_pos hα (sq_pos_of_pos hb)) (fun _ : Fin 1 ↦ V)
          physicalMeanEndpointOrder
        |physicalNormalizedMean P (L k) m hm (r₀ k) hA.le strength (ε k)
          (φ.sample W (ε k)) (φ.measurable_sample W (ε k)) q₀
          (unitTorusConstantDomain : UnitTorusL2) (C k,v)| ≤ A₀ k ∧
        ordinaryCumulantNorm 1 b (removeCumulantDiagonal (α*b^2) F) ≤ D₀ k := by
  obtain ⟨B₀,hB₀,hEarlier⟩ :=
    exists_eventually_physicalTerminalOrdinaryEarlier_control_on_prefix_weak_cutoff hm hδ hδsmall
  refine ⟨B₀,hB₀,?_⟩
  intro B hBwidth Ω _ P _ φ W c a α A d strength S Aband z₁ K tailRate Bmass k₀
    hc ha hα hα' hA hStep hSize hStrength hCrit hBmass hd hTailRate hk₀ hS hAband hz₁ hK e₃ e₄
  obtain ⟨p,D,E,hD,hE,hEarlier⟩ := hEarlier hBwidth φ W (K := K) hc ha hα hα' hA hStep hSize hd hTailRate
    hStrength hCrit hBmass hk₀ e₃ e₄ hS hAband
  intro I l ε C u i hε hCutoff tailConstant zMin zMax weakLower weakRate rareRate momentBefore momentJump
    L ζ r₀ hr₀ n q s data hi hu T U hPar hHistory
  let g (k : I) := coupling strength (ε k)
  let A₀ (k : I) := Aband*(g k)^2
  let D₀ (k : I) := D*(1+Real.log (L k))^p*(g k)^2
  have hg : Tendsto g l (𝓝 0) := (coupling_tendsto_real_cutoff_zero strength).comp hCutoff
  have hA₀ : Tendsto A₀ l (𝓝 0) := by
    simpa only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] using (hg.pow 2).const_mul Aband
  have hD₀ : Tendsto D₀ l (𝓝 0) := by
    have h := (((tendsto_logCutoff_power_mul_coupling strength p).comp hCutoff).mul hg).const_mul D
    simpa only [D₀,L,g,Function.comp_apply,mul_zero,pow_two,mul_assoc] using h
  refine ⟨A₀,D₀,hA₀,hD₀,?_⟩
  filter_upwards [hCutoff.eventually hEarlier,hPar,hHistory,
    hCutoff.eventually (eventually_physicalOrdinary_rgThreshold_covers hStrength.le hz₁ K k₀)]
    with k hEarly hP hH hCover j hj v hv q₀ μ b hb V F
  obtain ⟨hCB,hMin,hZmax,hWeakLo,hTail,hWeakRate,hRare⟩ := hP
  obtain ⟨_,hMean,hProjected,_,_⟩ := hEarly (hε k) (C k) hCB (tailConstant k) (zMin k) (zMax k) (weakLower k)
    (weakRate k) (rareRate k) (momentBefore k) (momentJump k)
    hMin (hCover.2.2.trans hZmax) hWeakLo hTail hWeakRate hRare hH.1 (i k) (hi k) (u k) (hu k)
    (fun p hp ↦ hH.2.1 p (hp.trans (hi k))) hH.2.2.1 hH.2.2.2 j hj v hv
  let Q := physicalScreeningPrefixes (q k) ⟨r₀ k,hr₀ k,B*r₀ k,δ⟩ j
  have hQ : Q = q₀ := by
    change physicalScreeningPrefixes (q k) _ j = (q k ∘ Fin.castLE (hi k)) ∘ Fin.castLE hj
    rw [physicalScreeningPrefixes_of_le (q k) _ (hj.trans (hi k))]
    funext p
    exact congrArg (q k) (Fin.ext rfl)
  change |physicalNormalizedMean P (L k) m hm (r₀ k) hA.le strength (ε k)
    (φ.sample W (ε k)) (φ.measurable_sample W (ε k)) Q (unitTorusConstantDomain : UnitTorusL2) (C k,v)| ≤ A₀ k
    at hMean
  rw [hQ] at hMean
  refine ⟨hMean,?_⟩
  change ordinaryCumulantNorm 1 b (removeCumulantDiagonal (α*cutoffTime (r₀ k) v)
    (physicalRelativeCumulant (physicalScreeningProductLaw P (L k) Q) (mul_pos hα (cutoffTime_pos (hr₀ k) v))
      (fun _ : Fin 1 ↦ ordinaryEffectivePath hm (r₀ k) (physicalScreeningValidOnProduct hm (U k) Q).operator v)
      physicalMeanEndpointOrder)) ≤ D₀ k at hProjected
  rw [hQ,ordinaryEffectivePath_eq_atRadius hm (hr₀ k) hb _ v rfl] at hProjected
  have hTime : cutoffTime (r₀ k) v = b^2 := cutoffTime_eq_clockRadius_sq (r₀ k) v
  have hCon {τ t : ℝ} (hτ : 0 < τ) (ht : 0 < t) (h : τ=t) :
      ordinaryCumulantNorm 1 b (removeCumulantDiagonal (α*τ)
        (physicalRelativeCumulant μ (mul_pos hα hτ) (fun _ : Fin 1 ↦ V) physicalMeanEndpointOrder)) =
      ordinaryCumulantNorm 1 b (removeCumulantDiagonal (α*t)
        (physicalRelativeCumulant μ (mul_pos hα ht) (fun _ : Fin 1 ↦ V) physicalMeanEndpointOrder)) := by
    subst t
    rfl
  exact (hCon (cutoffTime_pos (hr₀ k) v) (sq_pos_of_pos hb) hTime).ge.trans hProjected

end FixedMass

