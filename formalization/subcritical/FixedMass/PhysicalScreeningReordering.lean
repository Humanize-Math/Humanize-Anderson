import FixedMass.PhysicalCandidateOnlyPhase
import FixedMass.ScreeningRegionByScale
import FixedMass.RegionalCandidateResampling

/-! Grouping the actual marked Poisson entries by the private and common
regions preserves the physical screening operators. -/

open Function MeasureTheory Metric PAM4D Set
open scoped BigOperators ENNReal FixedMass InnerProductSpace NNReal

noncomputable section
namespace FixedMass

local instance physicalScreeningReordering_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem physicalScreeningPath_ofFn_eq_of_sameEntries
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] {n : ℕ}
    (m : ℝ) (hm : 0 < m) (U : ScreeningPotentialSection Ω) (V : ScreeningPotentialSection Ξ)
    (s : Fin n → ScreeningStep Ω) (t : Fin n → ScreeningStep Ξ)
    (p : Ω) (q : Ξ) (hRadius : ∀ i, (s i).radius = (t i).radius)
    (hEntries : ∀ i, ((s i).candidates p).sameEntries ((t i).candidates q))
    (hU : ∀ x : UnitTorus, U.value (p,x) = V.value (q,x)) (x : UnitTorus) :
    (physicalScreeningPath m hm U (List.ofFn s)).value (p,x) =
      (physicalScreeningPath m hm V (List.ofFn t)).value (q,x) :=
  physicalScreeningPath_ofFn_eq_on_ball_of_sameEntries m hm U V s t p q x 0 hRadius
    (fun i ↦ (hEntries i).restrict _) (fun y _ ↦ hU y) x (Metric.mem_closedBall_self le_rfl)

theorem physicalScreeningPath_eq_of_forall₂_sameEntries
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (m : ℝ) (hm : 0 < m) (U : ScreeningPotentialSection Ω) (V : ScreeningPotentialSection Ξ)
    (p : Ω) (q : Ξ) (ss : List (ScreeningStep Ω)) (tt : List (ScreeningStep Ξ))
    (hSteps : List.Forall₂ (fun s t ↦ s.radius = t.radius ∧ (s.candidates p).sameEntries (t.candidates q)) ss tt)
    (hU : ∀ x : UnitTorus, U.value (p,x) = V.value (q,x)) (x : UnitTorus) :
    (physicalScreeningPath m hm U ss).value (p,x) = (physicalScreeningPath m hm V tt).value (q,x) := by
  induction hSteps generalizing U V with
  | nil => exact hU x
  | @cons s t ss tt hHead hTail ih =>
      rw [physicalScreeningPath,physicalScreeningPath]
      apply ih
      intro y
      have h := physicalScreeningIncrement_eq_on_ball_of_sameEntries m hm s.radius U V
        s.candidates t.candidates p q y 0 (fun z _ ↦ hU z) (hHead.2.restrict _)
        (Metric.mem_closedBall_self le_rfl)
      change U.value (p,y)-physicalScreeningIncrement m hm s.radius U s.candidates (p,y) =
        V.value (q,y)-physicalScreeningIncrement m hm t.radius V t.candidates (q,y)
      rw [← hHead.1,h,hU y]

theorem physicalScreeningPath_ofFn_operator_eq_of_sameEntries
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] {n : ℕ}
    (m : ℝ) (hm : 0 < m) (U : ScreeningPotentialSection Ω) (V : ScreeningPotentialSection Ξ)
    (s : Fin n → ScreeningStep Ω) (t : Fin n → ScreeningStep Ξ)
    (p : Ω) (q : Ξ) (hRadius : ∀ i, (s i).radius = (t i).radius)
    (hEntries : ∀ i, ((s i).candidates p).sameEntries ((t i).candidates q))
    (hU : ∀ x : UnitTorus, U.value (p,x) = V.value (q,x)) :
    (physicalScreeningPath m hm U (List.ofFn s)).operator p =
      (physicalScreeningPath m hm V (List.ofFn t)).operator q := by
  ext f : 1
  apply Lp.ext
  filter_upwards [(physicalScreeningPath m hm U (List.ofFn s)).operator_coe p f,
    (physicalScreeningPath m hm V (List.ofFn t)).operator_coe q f] with x hx hy
  rw [hx,hy,physicalScreeningPath_ofFn_eq_of_sameEntries m hm U V s t p q hRadius hEntries hU x]

theorem physicalCandidateOnlyScreening_operator_eq_of_sameEntries
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] (m : ℝ) (hm : 0 < m)
    (s : ScreeningRadius) (U : ScreeningPotentialSection Ω) (V : ScreeningPotentialSection Ξ)
    (p : Ω) (q : Ξ) (w w' : UnitTorusCandidate) (hEntries : w.sameEntries w')
    (hU : ∀ x : UnitTorus, U.value (p,x) = V.value (q,x)) :
    (physicalCandidateOnlyScreening m hm s U).operator (p,w) =
      (physicalCandidateOnlyScreening m hm s V).operator (q,w') := by
  classical
  have hOp : U.operator p = V.operator q := by
    ext f : 1
    apply Lp.ext
    filter_upwards [U.operator_coe p f,V.operator_coe q f] with x hx hy
    rw [hx,hy,hU x]
  have hEnergy : screeningEnergy m hm s U p = screeningEnergy m hm s V q := by
    unfold screeningEnergy
    rw [hOp]
  have hReg (x : UnitTorus) : x ∈ physicalActiveCandidateRegion m hm s U (p,w) ↔
      x ∈ physicalActiveCandidateRegion m hm s V (q,w') := by
    change (∃ i : Fin w.1, (w.2 i).2 ≤ activationProbability s.delta
      (screeningEnergy m hm s U p (w.2 i).1) ∧ dist x (w.2 i).1 ≤ 2*s.width) ↔
      (∃ i : Fin w'.1, (w'.2 i).2 ≤ activationProbability s.delta
      (screeningEnergy m hm s V q (w'.2 i).1) ∧ dist x (w'.2 i).1 ≤ 2*s.width)
    rw [hEnergy]
    exact hEntries (fun c ↦ c.2 ≤ activationProbability s.delta (screeningEnergy m hm s V q c.1) ∧
      dist x c.1 ≤ 2*s.width)
  ext f : 1
  apply Lp.ext
  filter_upwards [(physicalCandidateOnlyScreening m hm s U).operator_coe (p,w) f,
    (physicalCandidateOnlyScreening m hm s V).operator_coe (q,w') f] with x h₁ h₂
  rw [h₁,h₂]
  change ((U.value (p,x)-(if x ∈ physicalActiveCandidateRegion m hm s U (p,w)
      then 2*s.radius⁻¹^2 else 0) : ℝ) : ℂ)*f x =
    ((V.value (q,x)-(if x ∈ physicalActiveCandidateRegion m hm s V (q,w')
      then 2*s.radius⁻¹^2 else 0) : ℝ) : ℂ)*f x
  rw [hU x,if_congr (hReg x) rfl rfl]

end FixedMass
