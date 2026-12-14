import FixedMass.PhysicalContinuationTails
import FixedMass.PhysicalCountertermBootstrap

/-! The finite physical screening experiment instantiated in the
continuation and shooting argument. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass

noncomputable section
namespace FixedMass

variable {Ω : Type*} [MeasurableSpace Ω]

def physicalContinuationData (P : Measure Ω) (L m : ℝ) (hm : 0 < m)
    {r₀ : ℝ} (hr₀ : 0 < r₀) {α : ℝ} (hα : 0 < α) {B : ℝ} (hB : 0 ≤ B)
    (strength ε : ℝ) (ξ : Ω → C(UnitTorus, ℂ)) (hξ : Measurable ξ)
    {n : ℕ} (q : Fin n → ScreeningRadius) (s : ℕ → ℝ) (f : UnitTorusL2)
    (meanConstant tailConstant zMin zMax weakLower weakRate : ℝ) (rareRate : ℕ → ℝ)
    (momentBefore momentJump : ℕ → ℝ → Prop) (C : ℝ) : ContinuationData :=
  let U := clampedScreeningInitial hB strength ε C ξ hξ
  let a := physicalCountertermMeanPiece P L m hm r₀ hB strength ε ξ hξ q s f
  let before (i : ℕ) (u z : ℝ) := if hi : i ≤ n then
    physicalOrdinaryRoughTail P L m hm hr₀ hα U (q ∘ Fin.castLE hi)
      (s i+(s (i+1)-s i)*u) z else 0
  {
    logScale := L
    coupling := coupling strength ε
    meanConstant := meanConstant
    tailConstant := tailConstant
    zMin := zMin
    zMax := zMax
    meanBefore := fun i ↦ a (2*i) C
    meanDuringJump := fun i ↦ a (2*i+1) C
    tailBefore := before
    tailDuringJump := fun i u z ↦ if hi : i < n then
      physicalInsertedRoughTail P L m hm hα U (physicalStagePrefix q ⟨i,hi⟩) u z else 0
    activationProbability := fun i ↦ if hi : i < n then
      physicalContinuationActivationProbability P L m hm U (physicalStagePrefix q ⟨i,hi⟩) else 0
    rareRate := rareRate
    weakBefore := fun i u ↦ ∀ z ≥ weakLower, before i u z ≤ Real.exp (-(weakRate*L*z^2))
    momentsBefore := fun i u ↦ i ≤ n → momentBefore i u
    momentsDuringJump := fun i u ↦ i < n → momentJump i u
  }

set_option maxHeartbeats 1300000 in
theorem physicalContinuationData_nextTail (P : Measure Ω) (L m : ℝ) (hm : 0 < m)
    {r₀ : ℝ} (hr₀ : 0 < r₀) {α : ℝ} (hα : 0 < α) {B : ℝ} (hB : 0 ≤ B)
    (strength ε : ℝ) (ξ : Ω → C(UnitTorus, ℂ)) (hξ : Measurable ξ)
    {n : ℕ} (q : Fin n → ScreeningRadius) (s : ℕ → ℝ) (f : UnitTorusL2)
    (hCut : ∀ i : Fin n, cutoffTime r₀ (s (i.val+1)) = (q i).radius^2)
    (meanConstant tailConstant zMin zMax weakLower weakRate : ℝ) (rareRate : ℕ → ℝ)
    (momentBefore momentJump : ℕ → ℝ → Prop) (C : ℝ) :
    let d := physicalContinuationData P L m hm hr₀ hα hB strength ε ξ hξ q s f
      meanConstant tailConstant zMin zMax weakLower weakRate rareRate momentBefore momentJump C
    ∀ i, d.tailBefore (i+1) 0 = d.tailDuringJump i 1 := by
  intro d i
  funext z
  by_cases hi : i < n
  · let U := clampedScreeningInitial hB strength ε C ξ hξ
    let q' := physicalStagePrefix q ⟨i,hi⟩
    have h' : i+1 ≤ n := Nat.succ_le_of_lt hi
    have hWhen : cutoffTime r₀ (s (i+1)) = (q' (Fin.last i)).radius^2 := by
      have hQ : q' (Fin.last i) = q ⟨i,hi⟩ := congrArg q (Fin.ext rfl)
      rw [hQ]
      exact hCut ⟨i,hi⟩
    simpa only [d,physicalContinuationData,dif_pos hi,dif_pos h',mul_zero,add_zero] using
      physicalOrdinaryRoughTail_eq_insertedRoughTail_one P L m hm hr₀ hα U q' (s (i+1)) z hWhen
  · have h' : ¬ i+1 ≤ n := by omega
    simp only [d,physicalContinuationData,dif_neg hi,dif_neg h']

end FixedMass
