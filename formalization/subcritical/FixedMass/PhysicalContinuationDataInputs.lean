import FixedMass.PhysicalContinuationData
import FixedMass.ContinuationMeanPrefix

/-! Only the realized intervals and actual insertions occur in the
finite continuation estimate used by the physical shooter. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass

noncomputable section
namespace FixedMass

set_option maxHeartbeats 1300000 in
theorem physicalContinuationData_inputsWithMeanPrefix
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (L m : ℝ) (hm : 0 < m)
    {r₀ : ℝ} (hr₀ : 0 < r₀) {α : ℝ} (hα : 0 < α) {B : ℝ} (hB : 0 ≤ B)
    (strength ε : ℝ) (ξ : Ω → C(UnitTorus, ℂ)) (hξ : Measurable ξ)
    {n : ℕ} (q : Fin n → ScreeningRadius) (s : ℕ → ℝ) (f : UnitTorusL2)
    (hCut : ∀ i : Fin n, cutoffTime r₀ (s (i.val+1)) = (q i).radius^2)
    (meanConstant tailConstant zMin zMax weakLower weakRate : ℝ) (rareRate : ℕ → ℝ)
    (momentBefore momentJump : ℕ → ℝ → Prop) (C : ℝ) :
    let d := physicalContinuationData P L m hm hr₀ hα hB strength ε ξ hξ q s f
      meanConstant tailConstant zMin zMax weakLower weakRate rareRate momentBefore momentJump C
    d.StrictRough (d.tailBefore 0 0) →
    (∀ i ≤ n, d.History i → d.Rough (d.tailBefore i 0) →
      ∀ u ∈ Icc (0:ℝ) 1, d.weakBefore i u) →
    (∀ i ≤ n, d.History i → ∀ u ∈ Icc (0:ℝ) 1,
      d.MeanPrefix i u → d.weakBefore i u → momentBefore i u) →
    (∀ i ≤ n, d.History i → ∀ u ∈ Icc (0:ℝ) 1,
      d.MeanPrefix i u → d.weakBefore i u → momentBefore i u → d.StrictRough (d.tailBefore i u)) →
    (∀ i < n, d.History i → d.MeanPrefix i 1 → d.weakBefore i 1 → momentBefore i 1 →
      d.activationProbability i ≤ d.rareBound i/2) →
    (∀ i < n, d.Rare i → d.MeanPrefix i 1 → momentBefore i 1 → ∀ u ∈ Icc (0:ℝ) 1,
      d.MeanJumpThrough i u → momentJump i u) →
    (∀ i < n, d.History i → d.Rare i → d.MeanPrefix i 1 → ∀ u ∈ Icc (0:ℝ) 1,
      d.MeanJumpThrough i u → momentJump i u → d.StrictRough (d.tailDuringJump i u)) →
    ContinuationInputsWithMeanPrefix d := by
  intro d hInit hWeak hMom hRough hRare hJumpMom hJumpRough
  refine ⟨hInit,physicalContinuationData_nextTail P L m hm hr₀ hα hB strength ε ξ hξ q s f hCut
    meanConstant tailConstant zMin zMax weakLower weakRate rareRate momentBefore momentJump C,?_,?_,?_,?_,?_,?_⟩
  · intro i hHistory hLeft u hu
    by_cases hi : i ≤ n
    · exact hWeak i hi hHistory hLeft u hu
    · intro z hz
      simp only [d,physicalContinuationData,dif_neg hi]
      positivity
  · intro i hHistory u hu hMean hW hi
    exact hMom i hi hHistory u hu hMean hW
  · intro i hHistory u hu hMean hW hM
    by_cases hi : i ≤ n
    · exact hRough i hi hHistory u hu hMean hW (hM hi)
    · intro z hz
      simp only [d,physicalContinuationData,dif_neg hi,ContinuationData.roughBound]
      positivity
  · intro i hHistory hMean hW hM
    by_cases hi : i < n
    · exact hRare i hi hHistory hMean hW (hM hi.le)
    · simp only [d,physicalContinuationData,dif_neg hi,ContinuationData.rareBound]
      positivity
  · intro i hR hMean hM u hu hJump hi
    exact hJumpMom i hi hR hMean (hM hi.le) u hu hJump
  · intro i hHistory hR hMean u hu hJump hM
    by_cases hi : i < n
    · exact hJumpRough i hi hHistory hR hMean u hu hJump (hM hi)
    · intro z hz
      simp only [d,physicalContinuationData,dif_neg hi,ContinuationData.roughBound]
      positivity

end FixedMass
