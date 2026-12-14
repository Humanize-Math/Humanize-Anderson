import FixedMass.PhysicalCoupledHistoryMarks
import FixedMass.PhysicalCoupledCandidateExterior
import FixedMass.ScreeningComparisonAlgebra

/-! Fixed physical histories agree as multiplication operators after
cutting off their deterministic region of disagreement. -/

open Function MeasureTheory Metric PAM4D Set
open scoped BigOperators ContinuousMap ENNReal FixedMass InnerProductSpace NNReal

noncomputable section
namespace FixedMass

local instance physicalCoupledLocalOperators_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem ScreeningPotentialSection.operator_mul_eq_of_matching_cutoff
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (U : ScreeningPotentialSection Ω) (V : ScreeningPotentialSection Ξ) (p : Ω) (q : Ξ)
    (χ : C(UnitTorus, ℂ)) (h : ∀ x : UnitTorus, χ x ≠ 0 → U.value (p,x) = V.value (q,x))
    (u : UnitTorusL2) :
    U.operator p (torusMultiplication χ u) = V.operator q (torusMultiplication χ u) := by
  apply Lp.ext
  filter_upwards [U.operator_coe p (torusMultiplication χ u), V.operator_coe q (torusMultiplication χ u),
    torusMultiplication_coe χ u] with x hU hV hχ
  rw [hU,hV,hχ]
  by_cases hx : χ x = 0
  · simp only [hx,zero_mul,mul_zero]
  · rw [h x hx]

namespace PhysicalCoupledLocationStage

def exteriorRadius : List PhysicalCoupledLocationStage → ℝ → ℝ
  | [],R => R
  | s::ss,R => exteriorRadius ss (R+max 0 (s.radius.width/2)+s.radius.inputReach)

theorem exteriorRadius_eq_add_sum (ss : List PhysicalCoupledLocationStage) (R : ℝ) :
    exteriorRadius ss R = R +
      (ss.map fun s ↦ max 0 (s.radius.width/2)+s.radius.inputReach).sum := by
  induction ss generalizing R with
  | nil => simp [exteriorRadius]
  | cons s ss ih =>
      simp only [exteriorRadius,ih,List.map_cons,List.sum_cons]
      ring

theorem exteriorRadius_eq_inputReach_sum (ss : List PhysicalCoupledLocationStage) (R : ℝ) :
    exteriorRadius ss R = R+(6/5)*(ss.map fun s ↦ s.radius.inputReach).sum := by
  induction ss generalizing R with
  | nil => simp [exteriorRadius]
  | cons s ss ih =>
      have h : max 0 (s.radius.width/2) = max 0 s.radius.width/2 := by
        by_cases hw : 0 ≤ s.radius.width
        · rw [max_eq_right hw,max_eq_right (div_nonneg hw (by norm_num))]
        · have hw' := le_of_not_ge hw
          rw [max_eq_left hw',max_eq_left (div_nonpos_of_nonpos_of_nonneg hw' (by norm_num)),zero_div]
      simp only [exteriorRadius,ih,List.map_cons,List.sum_cons,h,ScreeningRadius.inputReach]
      ring

theorem exteriorRadius_last_cutoff_le {R Q r B C : ℝ}
    (ss : List PhysicalCoupledLocationStage) (s : PhysicalCoupledLocationStage)
    (hR : R ≤ Q*r) (hB : 0 ≤ B) (hWidth : s.radius.width = B*r)
    (hr : 0 ≤ r) (hPrefix : (ss.map fun t ↦ t.radius.inputReach).sum ≤ C*r) :
    max (exteriorRadius ss R) (exteriorRadius ss R+max 0 (s.radius.width/2)+2*s.radius.width) ≤
      (Q+(6/5)*C+(5/2)*B)*r := by
  have hw : 0 ≤ s.radius.width := by rw [hWidth]; exact mul_nonneg hB hr
  have hLe : exteriorRadius ss R ≤ exteriorRadius ss R+max 0 (s.radius.width/2)+2*s.radius.width := by
    linarith only [hw,le_max_left 0 (s.radius.width/2)]
  rw [max_eq_right hLe,max_eq_right (div_nonneg hw (by norm_num)),exteriorRadius_eq_inputReach_sum,hWidth]
  have h := mul_le_mul_of_nonneg_left hPrefix (by norm_num : (0 : ℝ) ≤ 6/5)
  linarith only [hR,h]

theorem locationCondition_append {z : UnitTorus} {ss tt : List PhysicalCoupledLocationStage} {R : ℝ}
    (hLoc : LocationCondition z (ss++tt) R) :
    LocationCondition z ss R ∧ LocationCondition z tt (exteriorRadius ss R) := by
  induction ss generalizing R with
  | nil => exact ⟨trivial,hLoc⟩
  | cons s ss ih =>
      have h := ih hLoc.2.2.2
      exact ⟨⟨hLoc.1,hLoc.2.1,hLoc.2.2.1,h.1⟩,h.2⟩

theorem physicalScreeningPath_coupled_eq_exterior
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (m : ℝ) (hm : 0 < m) (p : Ω) (q : Ξ) (z : UnitTorus)
    (ss : List PhysicalCoupledLocationStage) (R : ℝ)
    (U : ScreeningPotentialSection Ω) (V : ScreeningPotentialSection Ξ)
    (hLoc : LocationCondition z ss R)
    (hU : ∀ x : UnitTorus, R < dist x z → U.value (p,x) = V.value (q,x))
    (b : History ss) (x : UnitTorus) (hx : exteriorRadius ss R < dist x z) :
    (physicalScreeningPath m hm U (screeningLocationHistorySteps (ss.map left) (leftHistory ss b))).value (p,x) =
      (physicalScreeningPath m hm V (screeningLocationHistorySteps (ss.map right) (rightHistory ss b))).value (q,x) := by
  induction ss generalizing R U V with
  | nil => exact hU x hx
  | cons s ss ih =>
      let S := R+max 0 (s.radius.width/2)
      let bₗ : Fin s.left.count → Bool := Fin.addCases b.1.1.1 b.1.2
      let bᵣ : Fin s.right.count → Bool := Fin.addCases b.1.1.2 b.1.2
      let U' := U.advanceFixedPattern m hm s.left bₗ
      let V' := V.advanceFixedPattern m hm s.right bᵣ
      have hR : R ≤ S := le_add_of_nonneg_right (le_max_left _ _)
      have hU' (y : UnitTorus) (hy : S+s.radius.inputReach < dist y z) :
          U'.value (p,y) = V'.value (q,y) :=
        s.advanceForced_eq_outside m hm U V p q b.1 z S hLoc.1 hLoc.2.1
          (fun w hw ↦ hU w (hR.trans_lt hw)) y hy
      exact ih (S+s.radius.inputReach) U' V' hLoc.2.2.2 hU' b.2 hx

theorem physicalCandidateOnlyScreening_coupled_operator_eq_after_cutoff
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (m : ℝ) (hm : 0 < m) (p : Ω) (q : Ξ) (z : UnitTorus)
    (ss : List PhysicalCoupledLocationStage) (R : ℝ)
    (U : ScreeningPotentialSection Ω) (V : ScreeningPotentialSection Ξ)
    (hLoc : LocationCondition z ss R)
    (hU : ∀ x : UnitTorus, R < dist x z → U.value (p,x) = V.value (q,x))
    (b : History ss) (s : PhysicalCoupledLocationStage) (b' : s.Pattern) (S : ℝ)
    (hLeft : ∀ i, dist (s.leftCentre i) z ≤ S) (hRight : ∀ i, dist (s.rightCentre i) z ≤ S)
    (χ : C(UnitTorus, ℂ))
    (hχ : ∀ x : UnitTorus, χ x ≠ 0 →
      max (exteriorRadius ss R) (S+2*s.radius.width) < dist x z) (u : UnitTorusL2) :
    let U' := physicalScreeningPath m hm U (screeningLocationHistorySteps (ss.map left) (leftHistory ss b))
    let V' := physicalScreeningPath m hm V (screeningLocationHistorySteps (ss.map right) (rightHistory ss b))
    let w := s.left.marked (s.left.forcedMarks (Fin.addCases b'.1.1 b'.2))
    let w' := s.right.marked (s.right.forcedMarks (Fin.addCases b'.1.2 b'.2))
    (physicalCandidateOnlyScreening m hm s.radius U').operator (p,w) (torusMultiplication χ u) =
      (physicalCandidateOnlyScreening m hm s.radius V').operator (q,w') (torusMultiplication χ u) := by
  intro U' V' w w'
  apply ScreeningPotentialSection.operator_mul_eq_of_matching_cutoff
  intro y hy
  have hF := hχ y hy
  have hPref := physicalScreeningPath_coupled_eq_exterior m hm p q z ss R U V hLoc hU b y
    ((le_max_left _ _).trans_lt hF)
  exact physicalCandidateOnlyScreening_value_eq_exterior_of_coupled s m hm U' V' p q b' z S hLeft hRight y
    ((le_max_right _ _).trans_lt hF) hPref

end PhysicalCoupledLocationStage
end FixedMass
