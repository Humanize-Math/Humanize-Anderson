import FixedMass.PhysicalTerminalSmallThresholdContinuation
import FixedMass.PhysicalTerminalOrdinaryWindowSequence
import FixedMass.PhysicalOrdinaryBoundedReached
import FixedMass.PhysicalOrdinaryFirstExitMargin

/-! The small-threshold and bounded-zoom alternatives use the original
terminal continuation data at one common pre-insertion rate. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 6900000 in
set_option maxRecDepth 3500 in
theorem exists_physicalTerminalOrdinary_margin_no_lowZoom_failure_uniform
    {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1/4) :
    ∃ B₀ : ℝ, 16 ≤ B₀ ∧
    ∀ {B : ℝ} (hBwidth : B₀ ≤ B) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {c a α A d strength Bmass z₁ M κ : ℝ} {k₀ : ℕ}
      (hc : 0 < c) (ha : 1 < a) (ha' : Real.log a ≤ Real.log (4/3)) (hα : 0 < α) (hα' : α ≤ 1/4)
      (hA : 0 < A) (hStep : a^2 ≤ 1+δ/2) (hSize : A*c^2 ≤ 1/8) (hd : 0 < d)
      (hStrength : 0 < strength) (hCrit : strength < lambdaCritical) (hBmass : (discriminant strength)⁻¹ < Bmass)
      (hz₁ : 0 < z₁) (hz₁₁ : z₁ ≤ 1) (hk₀ : 1 ≤ k₀)
      (hM : 0 ≤ M) (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hTalenti : TalentiSharpSobolev4)
      (e₃ : Fin 3 × Bool ≃ Fin ((2*3-1)+1)) (e₄ : Fin 4 × Bool ≃ Fin ((2*4-1)+1)),
    ∃ Bbudget rateMax : ℝ, 0 < Bbudget ∧ 0 < rateMax ∧
    ∀ {S Aband K before tailRate : ℝ}, 0 ≤ S → 0 ≤ Aband → 1 ≤ K → 0 < before → before ≤ rateMax → 0 < tailRate →
    before*z₁^2 < d →
    Real.sqrt (2*(((8/7:ℝ)^2)*before)*strength^2) ≤ min M ((1-κ)*Real.sqrt sobolevSq) →
    Bbudget*Real.sqrt (2*(((8/7:ℝ)^2)*before)*strength^2) < 1 →
    ∀ (ε C u z : ℕ → ℝ) (i : ℕ → ℕ)
      (hε : ∀ k, 0 < ε k) (hε₁ : ∀ k, ε k < 1)
      (hCutoff : Tendsto ε atTop cutoffFilter)
      (tailConstant zMin zMax weakLower weakRate : ℕ → ℝ) (rareRate : ℕ → ℕ → ℝ)
      (momentBefore momentJump : ℕ → ℕ → ℝ → Prop),
    let L (k : ℕ) := logCutoff (ε k)
    let r₀ (k : ℕ) := c*ε k
    let hr₀ (k : ℕ) := mul_pos hc (hε k)
    let n (k : ℕ) := screeningCount (r₀ k) a (terminalPhysicalRadius (ε k))
    let q (k : ℕ) := geometricScreeningSteps (rFinal := terminalPhysicalRadius (ε k)) (hr₀ k) ha B δ
    let s (k : ℕ) := physicalTerminalShootingClock a (terminalPhysicalClock c (ε k))
    let data (k : ℕ) := physicalContinuationData P (L k) m hm (hr₀ k) hα hA.le strength (ε k)
      (φ.sample W (ε k)) (φ.measurable_sample W (ε k)) (q k) (s k) (unitTorusConstantDomain : UnitTorusL2)
        Aband (tailConstant k) (zMin k) (zMax k) (weakLower k) (weakRate k) (rareRate k)
        (momentBefore k) (momentJump k) (C k)
    ∀ hi : ∀ k, i k ≤ n k, (∀ k, u k ∈ Icc (0:ℝ) 1) →
    let T (k : ℕ) := s k (i k)+(s k (i k+1)-s k (i k))*u k
    let r (k : ℕ) := r₀ k*Real.exp (T k)
    (∀ᶠ k in atTop, let ζ := roughThreshold strength (L k) k₀;
      |C k| * (r₀ k)^2 ≤ S*(coupling strength (ε k))^2 ∧
      zMin k ≤ ζ ∧ z₁ ≤ zMax k ∧ weakLower k ≤ K*ζ ∧ ζ ≤ z k ∧
      tailRate ≤ tailConstant k ∧ tailRate ≤ weakRate k ∧ (∀ j < n k, d ≤ rareRate k j)) →
    (∀ᶠ k in atTop, (data k).StrictRough ((data k).tailBefore 0 0) ∧
      (∀ j ≤ n k, (data k).History j → (data k).Rough ((data k).tailBefore j 0) →
        ∀ w ∈ Icc (0:ℝ) 1, (data k).weakBefore j w) ∧
      (data k).History (i k) ∧ (data k).MeanPrefix (i k) (u k)) →
    (∀ᶠ k in atTop, z k ≤ z₁) →
    (∀ᶠ k in atTop, Real.exp (-(before*L k*(z k)^2)) ≤ (data k).tailBefore (i k) (u k) (7*z k/8)) →
    (Tendsto z atTop (𝓝[>] (0:ℝ)) → False) ∧
    ∀ {s₀ w : ℝ}, 0 < s₀ → w ∈ Ioc 0 z₁ →
      Tendsto (fun k ↦ ε k/r k) atTop (𝓝 s₀) → Tendsto z atTop (𝓝 w) → False := by
  obtain ⟨B₀,hB₀,hSmall⟩ := exists_eventually_physicalTerminalSmallThreshold_continuation_with_margin_uniform hm hδ hδsmall
  obtain ⟨B₁,hB₁,hReached⟩ := exists_eventually_physicalTerminalOrdinaryWindow_of_continuation hm hδ hδsmall
  refine ⟨max B₀ B₁,hB₀.trans (le_max_left _ _),?_⟩
  intro B hBwidth Ω _ P _ φ W c a α A d strength Bmass z₁ M κ k₀
    hc ha ha' hα hα' hA hStep hSize hd hStrength hCrit hBmass hz₁ hz₁₁ hk₀ hM hκ hκ₁ hTalenti e₃ e₄
  have hB := hB₀.trans ((le_max_left B₀ B₁).trans hBwidth)
  obtain ⟨rateMax,hrateMax,hSmall⟩ := hSmall ((le_max_left B₀ B₁).trans hBwidth) φ W
    hc ha ha' hα hα' hA hStep hSize hd hStrength hCrit hBmass hz₁ hk₀ e₃ e₄
  obtain ⟨Bbudget,hBbudget,hBounded⟩ := exists_physicalOrdinary_boundedZoom_no_failure_on_reached_windows hm hδ hα hM
  refine ⟨Bbudget,rateMax,hBbudget,hrateMax,?_⟩
  intro S Aband K before tailRate hS hAband hK hBefore hRateCap hTailRate hRateRare hSob hBudget
    ε C u z i hε hε₁ hCutoff tailConstant zMin zMax weakLower weakRate rareRate momentBefore momentJump
    L r₀ hr₀ n q s data hi hu T r hPar hHistory hUpper hFailure
  constructor
  · intro hz
    have h := hSmall hS hAband hK hBefore hRateCap hTailRate ε C u z i hε hε₁ hCutoff hz tailConstant zMin zMax weakLower
      weakRate rareRate momentBefore momentJump hi hu hPar hHistory
    exact ((h.and hFailure).mono fun _ hn ↦ (not_lt_of_ge hn.2) hn.1).exists.choose_spec
  · intro s₀ w hs hw hZoom hz
    let ζ (k : ℕ) := roughThreshold strength (L k) k₀
    let U (k : ℕ) := clampedScreeningInitial hA.le strength (ε k) (C k) (φ.sample W (ε k)) (φ.measurable_sample W (ε k))
    let q' (k : ℕ) := q k ∘ Fin.castLE (hi k)
    have hWin := hReached ((le_max_right B₀ B₁).trans hBwidth) φ W
      (d := d) (S := S) (Aband := Aband) (k₀ := k₀) (tailRate := tailRate)
      hc ha hα hA.le hStep hSize hStrength hz₁ hK
    have hPar' : ∀ᶠ k in atTop, |C k| * (r₀ k)^2 ≤ S*(coupling strength (ε k))^2 ∧
      zMin k ≤ ζ k ∧ z₁ ≤ zMax k ∧ weakLower k ≤ K*ζ k ∧ tailRate ≤ tailConstant k ∧ tailRate ≤ weakRate k ∧
      ∀ j < n k, d ≤ rareRate k j :=
        hPar.mono fun _ hk ↦ ⟨hk.1,hk.2.1,hk.2.2.1,hk.2.2.2.1,hk.2.2.2.2.2⟩
    have hWin' := hWin.2 ε C u i hε hCutoff tailConstant zMin zMax weakLower weakRate rareRate
      momentBefore momentJump hi hu hPar' hHistory
    obtain ⟨n₀,hn₀⟩ := eventually_atTop.1 hWin'
    let σ (k : ℕ) := n₀+k
    have hσ : StrictMono σ := fun _ _ hab ↦ Nat.add_lt_add_left hab n₀
    have hσ' := hσ.tendsto_atTop
    let z' (k : ℕ) := 7*z (σ k)/8
    let w' := 7*w/8
    let c' := ((8/7:ℝ)^2)*before
    have hRate' : c'*(w')^2 < d := by
      have hh : c'*w'^2 = before*w^2 := by
        simpa only [c',w',mul_one] using physicalOrdinary_margin_exponent before 1 w
      rw [hh]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw.1.le hw.2 2) hBefore.le) hRateRare
    have hz' : Tendsto z' atTop (𝓝 w') := ((hz.comp hσ').const_mul 7).div_const 8
    have hPos : 0 < w' := by
      have hw₀ : 0 < w := hw.1
      dsimp only [w']
      positivity
    have hTop : w' ≤ 1 := by dsimp only [w']; linarith only [hw.2.trans hz₁₁]
    have hTop' : ∀ᶠ k in atTop, z' k ≤ 1 := by
      filter_upwards [hσ'.eventually hUpper] with k hk
      dsimp only [z']
      linarith only [hk.trans hz₁₁]
    have hC : ∀ᶠ k in atTop, |C (σ k)| * (c*ε (σ k))^2 ≤ S*(coupling strength (ε (σ k)))^2 :=
      hσ'.eventually (hPar.mono fun k hk ↦ hk.1)
    have hFail : ∀ᶠ k in atTop, Real.exp (-(c'*L (σ k)*(z' k)^2)) ≤
      physicalOrdinaryRoughTail P (L (σ k)) m hm (hr₀ (σ k)) hα (U (σ k)) (q' (σ k)) (T (σ k)) (z' k) := by
      filter_upwards [hσ'.eventually hFailure] with k hk
      change _ ≤ (if hj : i (σ k) ≤ n (σ k) then physicalOrdinaryRoughTail P (L (σ k)) m hm
        (hr₀ (σ k)) hα (U (σ k)) (q (σ k) ∘ Fin.castLE hj) (T (σ k)) (z' k) else 0) at hk
      rw [dif_pos (hi (σ k))] at hk
      simpa only [c',z',physicalOrdinary_margin_exponent] using hk
    exact hBounded P φ W hTalenti (ε ∘ σ) z' (C ∘ σ) (T ∘ σ) (fun k ↦ K*ζ (σ k))
      (fun k ↦ hε (σ k)) (fun k ↦ hε₁ (σ k)) ((tendsto_logCutoff_atTop.comp hCutoff).comp hσ')
      hs ha hc hB hA.le hStrength hC hκ hκ₁ (mul_nonneg (sq_nonneg _) hBefore.le) hPos hTop hz' hRate'
      hSob hBudget hk₀ (fun k ↦ q' (σ k)) (hZoom.comp hσ')
      (fun k ↦ (hn₀ (σ k) (Nat.le_add_right _ _)).1) hTop' hFail

set_option maxHeartbeats 4700000 in
set_option maxRecDepth 3500 in
theorem exists_physicalTerminalOrdinary_margin_no_lowZoom_failure
    {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1/4) :
    ∃ B₀ : ℝ, 16 ≤ B₀ ∧
    ∀ {B : ℝ} (hBwidth : B₀ ≤ B) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {c a α A d strength Bmass S Aband z₁ M κ : ℝ} {k₀ : ℕ}
      (hc : 0 < c) (ha : 1 < a) (ha' : Real.log a ≤ Real.log (4/3)) (hα : 0 < α) (hα' : α ≤ 1/4)
      (hA : 0 < A) (hStep : a^2 ≤ 1+δ/2) (hSize : A*c^2 ≤ 1/8) (hd : 0 < d)
      (hStrength : 0 < strength) (hCrit : strength < lambdaCritical) (hBmass : (discriminant strength)⁻¹ < Bmass)
      (hS : 0 ≤ S) (hAband : 0 ≤ Aband) (hz₁ : 0 < z₁) (hz₁₁ : z₁ ≤ 1) (hk₀ : 1 ≤ k₀)
      (hM : 0 ≤ M) (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hTalenti : TalentiSharpSobolev4)
      (e₃ : Fin 3 × Bool ≃ Fin ((2*3-1)+1)) (e₄ : Fin 4 × Bool ≃ Fin ((2*4-1)+1)),
    ∃ Bbudget rateMax : ℝ, 0 < Bbudget ∧ 0 < rateMax ∧
    ∀ {K before tailRate : ℝ}, 1 ≤ K → 0 < before → before ≤ rateMax → 0 < tailRate →
    before*z₁^2 < d →
    Real.sqrt (2*(((8/7:ℝ)^2)*before)*strength^2) ≤ min M ((1-κ)*Real.sqrt sobolevSq) →
    Bbudget*Real.sqrt (2*(((8/7:ℝ)^2)*before)*strength^2) < 1 →
    ∀ (ε C u z : ℕ → ℝ) (i : ℕ → ℕ)
      (hε : ∀ k, 0 < ε k) (hε₁ : ∀ k, ε k < 1)
      (hCutoff : Tendsto ε atTop cutoffFilter)
      (tailConstant zMin zMax weakLower weakRate : ℕ → ℝ) (rareRate : ℕ → ℕ → ℝ)
      (momentBefore momentJump : ℕ → ℕ → ℝ → Prop),
    let L (k : ℕ) := logCutoff (ε k)
    let r₀ (k : ℕ) := c*ε k
    let hr₀ (k : ℕ) := mul_pos hc (hε k)
    let n (k : ℕ) := screeningCount (r₀ k) a (terminalPhysicalRadius (ε k))
    let q (k : ℕ) := geometricScreeningSteps (rFinal := terminalPhysicalRadius (ε k)) (hr₀ k) ha B δ
    let s (k : ℕ) := physicalTerminalShootingClock a (terminalPhysicalClock c (ε k))
    let data (k : ℕ) := physicalContinuationData P (L k) m hm (hr₀ k) hα hA.le strength (ε k)
      (φ.sample W (ε k)) (φ.measurable_sample W (ε k)) (q k) (s k) (unitTorusConstantDomain : UnitTorusL2)
        Aband (tailConstant k) (zMin k) (zMax k) (weakLower k) (weakRate k) (rareRate k)
        (momentBefore k) (momentJump k) (C k)
    ∀ hi : ∀ k, i k ≤ n k, (∀ k, u k ∈ Icc (0:ℝ) 1) →
    let T (k : ℕ) := s k (i k)+(s k (i k+1)-s k (i k))*u k
    let r (k : ℕ) := r₀ k*Real.exp (T k)
    (∀ᶠ k in atTop, let ζ := roughThreshold strength (L k) k₀;
      |C k| * (r₀ k)^2 ≤ S*(coupling strength (ε k))^2 ∧
      zMin k ≤ ζ ∧ z₁ ≤ zMax k ∧ weakLower k ≤ K*ζ ∧ ζ ≤ z k ∧
      tailRate ≤ tailConstant k ∧ tailRate ≤ weakRate k ∧ (∀ j < n k, d ≤ rareRate k j)) →
    (∀ᶠ k in atTop, (data k).StrictRough ((data k).tailBefore 0 0) ∧
      (∀ j ≤ n k, (data k).History j → (data k).Rough ((data k).tailBefore j 0) →
        ∀ w ∈ Icc (0:ℝ) 1, (data k).weakBefore j w) ∧
      (data k).History (i k) ∧ (data k).MeanPrefix (i k) (u k)) →
    (∀ᶠ k in atTop, z k ≤ z₁) →
    (∀ᶠ k in atTop, Real.exp (-(before*L k*(z k)^2)) ≤ (data k).tailBefore (i k) (u k) (7*z k/8)) →
    (Tendsto z atTop (𝓝[>] (0:ℝ)) → False) ∧
    ∀ {s₀ w : ℝ}, 0 < s₀ → w ∈ Ioc 0 z₁ →
      Tendsto (fun k ↦ ε k/r k) atTop (𝓝 s₀) → Tendsto z atTop (𝓝 w) → False := by
  obtain ⟨B₀,hB₀,hBound⟩ := exists_physicalTerminalOrdinary_margin_no_lowZoom_failure_uniform hm hδ hδsmall
  refine ⟨B₀,hB₀,?_⟩
  intro B hBwidth Ω _ P _ φ W c a α A d strength Bmass S Aband z₁ M κ k₀
    hc ha ha' hα hα' hA hStep hSize hd hStrength hCrit hBmass hS hAband hz₁ hz₁₁ hk₀ hM hκ hκ₁ hTalenti e₃ e₄
  obtain ⟨Bbudget,cap,hBbudget,hcap,hApply⟩ := hBound hBwidth φ W hc ha ha' hα hα' hA hStep hSize hd
    hStrength hCrit hBmass hz₁ hz₁₁ hk₀ hM hκ hκ₁ hTalenti e₃ e₄
  exact ⟨Bbudget,cap,hBbudget,hcap,fun {K before tailRate} ↦
    hApply (K := K) (before := before) (tailRate := tailRate) hS hAband⟩

end FixedMass

