import FixedMass.PhysicalContinuationData
import FixedMass.ContinuationPrefixBeforeMoments
import FixedMass.PhysicalArityMeanBand

/-! Reading the historical rare bound, the current weak tail and the
mean band on the same physical prefix laws. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass Classical ENNReal

noncomputable section
namespace FixedMass

local instance physicalContinuationPrefixBoundsUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2300000 in
theorem physicalContinuationData_prefix_bounds
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {L m r₀ α B ε : ℝ} (hL : 0 ≤ L) (hm : 0 < m) (hr₀ : 0 < r₀) (hα : 0 < α) (hB : 0 ≤ B)
    (strength C : ℝ) {n : ℕ} (q : Fin n → ScreeningRadius) (s : ℕ → ℝ) (hs : Monotone s)
    (meanConstant tailConstant zMin zMax weakLower weakRate : ℝ) (rareRate : ℕ → ℝ)
    (momentBefore momentJump : ℕ → ℝ → Prop)
    {i : ℕ} (hi : i ≤ n) {u z c : ℝ} (hu : 0 ≤ u)
    (hz : z ∈ Icc zMin zMax) (hzLower : weakLower ≤ z)
    (hc : c ≤ tailConstant) (hc' : c ≤ weakRate) :
    let ξ := φ.sample W ε
    let hξ := φ.measurable_sample W ε
    let U := clampedScreeningInitial hB strength ε C ξ hξ
    let f := (unitTorusConstantDomain : UnitTorusL2)
    let d := physicalContinuationData P L m hm hr₀ hα hB strength ε ξ hξ q s f
      meanConstant tailConstant zMin zMax weakLower weakRate rareRate momentBefore momentJump C
    let β (j : ℕ) := if j=i then s i+(s (i+1)-s i)*u else s (j+1)
    d.History i → d.MeanPrefix i u → (∀ v ∈ Icc (0:ℝ) u, d.weakBefore i v) →
    (∀ j (hj : j ≤ i) t, t ∈ Icc (s j) (β j) →
      physicalOrdinaryRoughTail P L m hm hr₀ hα U (q ∘ Fin.castLE (hj.trans hi)) t z ≤
        Real.exp (-(c*L*z^2)) ∧
      |physicalNormalizedMean P L m hm r₀ hB strength ε ξ hξ (q ∘ Fin.castLE (hj.trans hi)) f (C,t)| ≤
        d.meanBound) ∧
    (∀ j (hj : j < i),
      let b := q ⟨j,hj.trans_le hi⟩
      let q₀ := q ∘ Fin.castLE (hj.le.trans hi)
      let μ := physicalScreeningProductLaw P L q₀
      μ {p | screeningEnergy m hm b (physicalScreeningOnProduct m hm U q₀) p 0 < 5*b.delta} ≤
        ENNReal.ofReal (Real.exp (-(rareRate j*L)))) := by
  intro ξ hξ U f d β hHistory hMean hW
  have hTail := continuation_tail_at_threshold_of_prefix d hz hzLower hL hc hc'
    (fun _ _ hW' ↦ hW') hHistory hW
  constructor
  · intro j hj t ht
    let vMax := if j=i then u else (1:ℝ)
    have hvMax : 0 ≤ vMax := by
      by_cases he : j=i
      · simpa only [vMax,if_pos he] using hu
      · simp only [vMax,if_neg he,zero_le_one]
    have hβ : β j = s j+(s (j+1)-s j)*vMax := by
      by_cases he : j=i
      · subst j
        simp only [β,vMax,if_pos rfl]
      · simp only [β,vMax,if_neg he,mul_one]
        ring
    rw [hβ] at ht
    obtain ⟨v,hv,hvT⟩ := exists_parameter_of_mem_clock_interval (hs (Nat.le_succ j)) hvMax ht
    have hTail' := hTail j hj v hv
    have hBound : |d.meanBefore j v| ≤ d.meanBound := by
      by_cases he : j=i
      · subst j
        apply hMean.2 v
        simpa only [vMax,if_pos rfl] using hv
      · apply (hMean.1 j (lt_of_le_of_ne hj he)).1 v
        simpa only [vMax,if_neg he] using hv
    have hjn := hj.trans hi
    have hPiece := physicalCountertermMeanPiece_even P L m hm r₀ hB strength ε ξ hξ hjn q s f C v
    constructor
    · simpa only [d,physicalContinuationData,dif_pos hjn,hvT] using hTail'
    · change |physicalCountertermMeanPiece P L m hm r₀ hB strength ε ξ hξ q s f (2*j) C v| ≤ d.meanBound at hBound
      rwa [hPiece,hvT] at hBound
  · intro j hj b q₀ μ
    let hjn := hj.trans_le hi
    let q' := physicalStagePrefix q ⟨j,hjn⟩
    have hQ : q' ∘ Fin.castSucc = q₀ := by funext l; exact congrArg q (Fin.ext rfl)
    have hB' : q' (Fin.last j) = b := congrArg q (Fin.ext rfl)
    have hRare := (hHistory j hj).2.1
    change (if h : j < n then physicalContinuationActivationProbability P L m hm U
      (physicalStagePrefix q ⟨j,h⟩) else 0) ≤ Real.exp (-rareRate j*L) at hRare
    rw [dif_pos hjn] at hRare
    change physicalContinuationActivationProbability P L m hm U q' ≤ _ at hRare
    unfold physicalContinuationActivationProbability at hRare
    rw [hQ,hB'] at hRare
    rw [← ofReal_measureReal (μ := μ)]
    exact ENNReal.ofReal_le_ofReal (by simpa only [neg_mul] using hRare)

end FixedMass
