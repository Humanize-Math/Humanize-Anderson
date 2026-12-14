import FixedMass.PhysicalCandidateLatePhase
import FixedMass.PhysicalCandidateUncoveredPhase

/-! Full phase comparison for the late part of the geometric schedule. -/

open Filter Function MeasureTheory Metric PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal FixedMass InnerProductSpace NNReal Topology

noncomputable section
namespace FixedMass

local instance physicalCandidateLateFullPhase_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem norm_physicalFullScreeningPhase_sub_prefix_le_of_late
    {Ω J : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (m : ℝ) (hm : 0 < m) (q : ScreeningRadius) (U : ScreeningPotentialSection Ω)
    {σ g : ℝ} (hσ : 0 < σ) (hg : 0 < g) (s : Finset J) (f : J → UnitTorusL2)
    {ε c I γ B : ℝ} (hε : 0 < ε) (hε₁ : ε < 1) (hc : 0 < c)
    (hδ : 0 < q.delta) (hB : 0 < B) (hWidth : q.width = B*q.radius) (hSmall : q.width ≤ 8)
    (hRare : ∀ x : UnitTorus, P {ω | screeningEnergy m hm q U ω x < 5*q.delta} ≤
      ENNReal.ofReal (Real.exp (-I*logCutoff ε)))
    (hBudget : 2*(1-scaleFraction ε c q.radius)+γ ≤ I)
    (hLate : 1-scaleFraction ε c q.radius ≤ γ/4) :
    let L := logCutoff ε
    let ν := poissonCandidates unitTorusMarkedCentreLaw (q.poissonRate L)
    let F := physicalFullScreeningPhase m hm q U σ g s f
    ‖(∫ p, F p ∂P.prod ν) -
      (∫ p, physicalScreeningPhaseReadout m hm σ g s f (U.operator p) ∂P)‖ ≤
        2*((11*(1/(q.width/16)))^4*Real.exp (-((B/8)^4*L^2))) +
          2*L^2*c⁻¹^4*Real.exp (-(γ/2)*L) := by
  intro L ν F
  let H := physicalCandidateOnlyPhase m hm q U σ g s f
  let E := ∫ p, physicalScreeningPhaseReadout m hm σ g s f (U.operator p) ∂P
  have hCover := norm_physicalFullScreeningPhase_integral_sub_candidateOnly_of_coverage
    P m hm q U hσ hg s f L B hB hWidth hSmall
  have hBudget₄ : 4*(1-scaleFraction ε c q.radius)+γ/2 ≤ I := by
    linarith only [hBudget,hLate]
  have hRare' := norm_physicalCandidateOnlyPhase_full_le_of_late_budget P m hm q U
    hσ hg s f hε hε₁ hc hδ hRare hBudget₄
  have hTri : ‖(∫ p, F p ∂P.prod ν) - E‖ ≤
      ‖(∫ p, F p ∂P.prod ν) - (∫ p, H p ∂P.prod ν)‖ +
      ‖(∫ p, H p ∂P.prod ν) - E‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
  exact hTri.trans (add_le_add hCover hRare')

end FixedMass
