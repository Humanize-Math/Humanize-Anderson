import Critical.ShortCubicDiagonal

/-! Enumeration of singleton splittings of the remaining two slots. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force.Mean.Tree
open Function MeasureTheory PAM4D FixedMass ShortTest Filter Method Seed Set OffBall Modes
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 550000


local instance : OpensMeasurableSpace Pair := inferInstanceAs (OpensMeasurableSpace (UnitTorus × UnitTorus))
local instance : SecondCountableTopology Pair :=
  inferInstanceAs (SecondCountableTopology (UnitTorus × UnitTorus))
variable {G : KineticMatrix} {a : RealAxis.HeatSymbol} {x : ℝ}


local instance (priority := 2000) diagonalRowDecEq : DecidableEq (Fin 3) := Classical.decEq _

def six (f : Fin 3 → Fin 3 → Fin 3 → ℂ) :=
  f 0 1 2 + f 0 2 1 + f 1 0 2 + f 1 2 0 + f 2 0 1 + f 2 1 0

def branch (X : UnitTorusOperator) (x : ℝ) (p : Vertices) (q i j : Fin 3) : ℂ :=
  ⟪tip x p q false {i},X (tip x p q true {j})⟫_ℂ

def table (X : UnitTorusOperator) (x : ℝ) (p : Vertices) := six (branch X x p)

private theorem row (q i j : Fin 3) (hd : i ≠ j) (hr : hierarchyRemaining q = {i,j})
    (F : Finset (Fin 3) → Finset (Fin 3) → ℂ) :
    (∑ S : WilsonEndpointSplit q,
      if S.1.card = 1 then F S.1 (hierarchyRemaining q \ S.1) else 0) =
      F {i} {j} + F {j} {i} := by
  let g (S : Finset (Fin 3)) := if S.card = 1 then F S (hierarchyRemaining q \ S) else 0
  have he : ((hierarchyRemaining q).powerset.filter (fun S => S.card = 1)) = {{i},{j}} := by
    ext S
    rw [Finset.mem_filter,Finset.mem_powerset,hr,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨hs,hc⟩
      obtain ⟨k,rfl⟩ := Finset.card_eq_one.mp hc
      simpa using hs
    · rintro (rfl|rfl) <;> simp
  have hl : hierarchyRemaining q \ {i} = {j} := by rw [hr]; ext k; by_cases h : k = i <;> simp [h,hd]
  have hk : hierarchyRemaining q \ {j} = {i} := by rw [hr]; ext k; by_cases h : k = i <;> simp [h,hd]
  have hh : (∑ S : WilsonEndpointSplit q, g S.1) =
      ∑ S ∈ (hierarchyRemaining q).powerset, g S :=
    Finset.sum_attach (hierarchyRemaining q).powerset g
  refine hh.trans ?_
  unfold g
  rw [← Finset.sum_filter,he,Finset.sum_pair (by simpa using hd),hl,hk]

private theorem left_slots : hierarchyRemaining (0 : Fin 3) = {1,2} := by
  ext i; simp only [hierarchyRemaining,Finset.mem_erase,Finset.mem_univ,and_true,
    Finset.mem_insert,Finset.mem_singleton]; omega
private theorem middle_slots : hierarchyRemaining (1 : Fin 3) = {0,2} := by
  ext i; simp only [hierarchyRemaining,Finset.mem_erase,Finset.mem_univ,and_true,
    Finset.mem_insert,Finset.mem_singleton]; omega
private theorem right_slots : hierarchyRemaining (2 : Fin 3) = {0,1} := by
  ext i; simp only [hierarchyRemaining,Finset.mem_erase,Finset.mem_univ,and_true,
    Finset.mem_insert,Finset.mem_singleton]; omega

theorem core_eq (hG : matrixCube G (1/8)) (ha : a = matrixHeat G hG)
    (x : ℝ) (p : Vertices) (c : ℂ) :
    PairPath.core (joiner a x) (radiusTime x/16) c p = c^2 * table (connector a x) x p := by
  let F (q : Fin 3) (A B : Finset (Fin 3)) :=
    c^2 * ⟪tip x p q false A,connector a x (tip x p q true B)⟫_ℂ
  have h (q i j : Fin 3) (hd : i ≠ j) (hr : hierarchyRemaining q = {i,j}) :
      (∑ S : WilsonEndpointSplit q, physicalThirdDiagonalTerm (radiusTime x/16)
        (joiner a x) c q S p) = c^2 * branch (connector a x) x p q i j +
          c^2 * branch (connector a x) x p q j i := by
    simp_rw [diagonal_split hG ha]
    exact row q i j hd hr (F q)
  rw [PairPath.core,Fin.sum_univ_three,h 0 1 2 (by omega) left_slots,
    h 1 0 2 (by omega) middle_slots,h 2 0 1 (by omega) right_slots,table,six]
  ring

end Critical.Shield.Alarm.Mass.Force.Mean.Tree
