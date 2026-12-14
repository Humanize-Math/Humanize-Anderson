import FixedMass.ScreeningRegionByScale
import FixedMass.RegionalCandidateResampling

/-! Deterministic support propagation for the shared decisions in the
two-configuration Poisson comparison. -/

open Function MeasureTheory Metric PAM4D Set
open scoped BigOperators ENNReal FixedMass InnerProductSpace NNReal Topology

noncomputable section
namespace FixedMass

local instance physicalSharedActivation_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem outsideRegion_of_mem_closedBall {z x y : UnitTorus} {R d : ℝ}
    (hy : R+d < dist y z) (hx : x ∈ Metric.closedBall y d) : R < dist x z := by
  have hd := Metric.mem_closedBall.mp hx
  have h := dist_triangle y x z
  rw [dist_comm y x] at h
  linarith only [hy,hd,h]

theorem physicalScreeningPath_ofFn_eq_outside_of_sameEntries
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] {n : ℕ}
    (m : ℝ) (hm : 0 < m) (U : ScreeningPotentialSection Ω) (V : ScreeningPotentialSection Ξ)
    (s : Fin n → ScreeningStep Ω) (t : Fin n → ScreeningStep Ξ)
    (p : Ω) (p' : Ξ) (z : UnitTorus) (R : ℝ)
    (hRadius : ∀ i, (s i).radius = (t i).radius)
    (hEntries : ∀ i, (restrictCandidates (screeningCentreRegion z R)ᶜ ((s i).candidates p)).sameEntries
      (restrictCandidates (screeningCentreRegion z R)ᶜ ((t i).candidates p')))
    (hU : ∀ x : UnitTorus, R < dist x z → U.value (p,x) = V.value (p',x)) :
    ∀ y : UnitTorus, R+screeningScheduleInputReach (fun i ↦ (s i).radius) < dist y z →
      (physicalScreeningPath m hm U (List.ofFn s)).value (p,y) =
        (physicalScreeningPath m hm V (List.ofFn t)).value (p',y) := by
  intro y hy
  let q (i : Fin n) := (s i).radius
  have hLocal (i : Fin n) : (restrictCandidates (screeningCentreRegion y (0+screeningScheduleCentreReach q i))
      ((s i).candidates p)).sameEntries
      (restrictCandidates (screeningCentreRegion y (0+screeningScheduleCentreReach q i))
        ((t i).candidates p')) := by
    let D := screeningCentreRegion y (0+screeningScheduleCentreReach q i)
    let E := (screeningCentreRegion z R)ᶜ
    have hSub : D ⊆ E := by
      intro x hx
      have hR : R+screeningScheduleCentreReach q i < dist y z :=
        (add_le_add_left (screeningScheduleCentreReach_le_inputReach q i) R).trans_lt hy
      have hx' : x.1 ∈ Metric.closedBall y (screeningScheduleCentreReach q i) := by
        simpa only [D,screeningCentreRegion,mem_preimage,zero_add] using hx
      have hxR := outsideRegion_of_mem_closedBall hR hx'
      change x.1 ∉ Metric.closedBall z R
      exact fun ha ↦ (not_le_of_gt hxR) (Metric.mem_closedBall.mp ha)
    have h := (hEntries i).restrict D
    rwa [restrictCandidates_of_subset hSub,restrictCandidates_of_subset hSub] at h
  have hIni (x : UnitTorus) (hx : x ∈ Metric.closedBall y (0+screeningScheduleInputReach q)) :
      U.value (p,x) = V.value (p',x) :=
    hU x (outsideRegion_of_mem_closedBall hy (by simpa only [zero_add] using hx))
  exact physicalScreeningPath_ofFn_eq_on_ball_of_sameEntries m hm U V s t p p' y 0 hRadius
    hLocal hIni y (Metric.mem_closedBall_self le_rfl)

/-- In the coupled histories all tests at exterior centres use the same
energy. This statement can be applied at every real Gaussian coordinate
with the earlier decisions fixed. -/
theorem screeningEnergy_after_sameExteriorHistory_eq
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] {n : ℕ}
    (m : ℝ) (hm : 0 < m) (U : ScreeningPotentialSection Ω) (V : ScreeningPotentialSection Ξ)
    (s : Fin n → ScreeningStep Ω) (t : Fin n → ScreeningStep Ξ)
    (p : Ω) (p' : Ξ) (z : UnitTorus) (R : ℝ)
    (hRadius : ∀ i, (s i).radius = (t i).radius)
    (hEntries : ∀ i, (restrictCandidates (screeningCentreRegion z R)ᶜ ((s i).candidates p)).sameEntries
      (restrictCandidates (screeningCentreRegion z R)ᶜ ((t i).candidates p')))
    (hU : ∀ x : UnitTorus, R < dist x z → U.value (p,x) = V.value (p',x))
    (q : ScreeningRadius) (y : UnitTorus)
    (hy : R+screeningScheduleInputReach (fun i ↦ (s i).radius)+q.width/2 < dist y z) :
    screeningEnergy m hm q (physicalScreeningPath m hm U (List.ofFn s)) p y =
      screeningEnergy m hm q (physicalScreeningPath m hm V (List.ofFn t)) p' y := by
  apply screeningEnergy_eq_of_agree
  intro x hx
  exact physicalScreeningPath_ofFn_eq_outside_of_sameEntries m hm U V s t p p' z R
    hRadius hEntries hU x (outsideRegion_of_mem_closedBall hy hx)

end FixedMass
