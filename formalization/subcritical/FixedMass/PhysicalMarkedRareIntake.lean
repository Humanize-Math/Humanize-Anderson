import FixedMass.RareMarkedActivationLaw
import FixedMass.PhysicalActivationRareIntake

/-! The marked first-exit threshold supplies the physical rare cost
directly on the original full-schedule law. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

theorem eventually_measure_physicalMarkedActivation_ge_of_half_failure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m strength ν t : ℝ} (hm : 0 < m)
    (hs : 0 < strength) (hs' : strength < lambdaCritical) (ht : t ≤ 1)
    {N : ℕ → ℕ} (q : ∀ n, Fin (N n) → ScreeningRadius)
    (focus : ∀ n, Fin (N n)) (U : ℕ → ScreeningPotentialSection Ω)
    (L win : ℕ → ℝ) (hL : Tendsto L atTop atTop)
    (hWin : Tendsto win atTop (𝓝 t)) (hWinSmall : ∀ᶠ n in atTop, win n ≤ 1) :
    let M n := physicalScreeningProductLaw P (L n) (q n)
    let pre n := physicalScreeningOnSchedulePrefix m hm (U n) (q n) (Nat.le_of_lt (focus n).isLt)
    let E n := {w | screeningEnergy m hm (q n (focus n)) (pre n) w 0 < 5*(q n (focus n)).delta}
    (∀ᶠ n in atTop, (1/2)*Real.exp (-(ldBudget strength ν (win n)*L n)) ≤
      physicalContinuationActivationProbability P (L n) m hm (U n) (physicalStagePrefix (q n) (focus n))) →
    ∀ b > ldBudget strength ν t, ∀ᶠ n in atTop, ENNReal.ofReal (Real.exp (-b*L n)) ≤ M n (E n) := by
  intro M pre E hFail
  letI (n : ℕ) : IsProbabilityMeasure (M n) := physicalScreeningProductLaw_isProbabilityMeasure P (L n) (q n)
  have hFail' : ∀ᶠ n in atTop, (1/2)*Real.exp (-(ldBudget strength ν (win n)*L n)) ≤ (M n).real (E n) :=
    hFail.mono fun n hn => hn.trans_eq (measureReal_physicalMarkedActivation_preimage_eq P (L n) m hm
      (U n) (q n) (focus n)).symm
  simpa only [neg_mul] using rareActivation_exponential_rate_of_failure M hs hs' ht L win hL hWin hWinSmall E hFail'

end FixedMass
