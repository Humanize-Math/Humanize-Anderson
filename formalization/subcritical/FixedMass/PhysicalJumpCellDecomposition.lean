import FixedMass.ScreeningLastJump
import FixedMass.PhysicalCoarseMesh

/-! The screened modification is the sum of its literal multiplier
restrictions to the physical source cells. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

namespace ScreeningPotentialSection

variable {Ω : Type*} [MeasurableSpace Ω]

def restrictValue (A : ScreeningPotentialSection Ω) (S : Set UnitTorus) (hS : MeasurableSet S) :
    ScreeningPotentialSection Ω where
  value p := S.indicator (fun x ↦ A.value (p.1,x)) p.2
  measurable_value := by
    change Measurable ((Prod.snd ⁻¹' S).indicator A.value)
    exact A.measurable_value.indicator (hS.preimage measurable_snd)
  bound := A.bound
  bound_nonneg := A.bound_nonneg
  abs_le_bound p := by
    by_cases h : p.2 ∈ S
    · rw [indicator_of_mem h]; exact A.abs_le_bound p
    · rw [indicator_of_not_mem h,abs_zero]; exact A.bound_nonneg

theorem restrictValue_zero_outside (A : ScreeningPotentialSection Ω) (S : Set UnitTorus)
    (hS : MeasurableSet S) (ω : Ω) {x : UnitTorus} (hx : x ∉ S) :
    (A.restrictValue S hS).value (ω,x) = 0 := by
  change S.indicator (fun z ↦ A.value (ω,z)) x = 0
  exact indicator_of_not_mem hx _

theorem restrictValue_operator_eq_zero_of_eq_zero_on (A : ScreeningPotentialSection Ω)
    (S : Set UnitTorus) (hS : MeasurableSet S) (ω : Ω)
    (hA : ∀ x ∈ S, A.value (ω,x) = 0) : (A.restrictValue S hS).operator ω = 0 := by
  ext f : 1
  apply Lp.ext
  filter_upwards [(A.restrictValue S hS).operator_coe ω f,Lp.coeFn_zero ℂ 2 (volume : Measure UnitTorus)]
    with x hx h0
  change ((A.restrictValue S hS).operator ω f) x = (0 : UnitTorusL2) x
  rw [hx,h0]
  have h : (A.restrictValue S hS).value (ω,x) = 0 := by
    change S.indicator (fun z ↦ A.value (ω,z)) x = 0
    by_cases h : x ∈ S
    · exact (indicator_of_mem h _).trans (hA x h)
    · exact A.restrictValue_zero_outside S hS ω h
  rw [h,Complex.ofReal_zero,zero_mul]
  rfl

private theorem coeFn_finset_sum_torusL2 {I : Type*} (s : Finset I) (f : I → UnitTorusL2) :
    ⇑(∑ i ∈ s, f i) =ᵐ[(volume : Measure UnitTorus)] fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (Lp.coeFn_zero ℂ 2 (volume : Measure UnitTorus))
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    filter_upwards [Lp.coeFn_add (f j) (∑ i ∈ s, f i),ih] with x hx hi
    rw [hx,Pi.add_apply,hi]

set_option maxHeartbeats 850000 in
theorem sum_restrictValue_operator_eq {I : Type*} [Fintype I] (A : ScreeningPotentialSection Ω)
    (S : I → Set UnitTorus) (hS : ∀ i, MeasurableSet (S i))
    (hDis : Pairwise (Disjoint on S)) (hCover : ∀ x, ∃ i, x ∈ S i) (ω : Ω) :
    ∑ i, (A.restrictValue (S i) (hS i)).operator ω = A.operator ω := by
  classical
  ext f : 1
  simp only [ContinuousLinearMap.sum_apply]
  apply Lp.ext
  filter_upwards [coeFn_finset_sum_torusL2 Finset.univ (fun i ↦ (A.restrictValue (S i) (hS i)).operator ω f),
    (ae_all_iff.2 fun i ↦ (A.restrictValue (S i) (hS i)).operator_coe ω f),
    A.operator_coe ω f] with x hSum hEach hTotal
  rw [hSum,hTotal]
  simp_rw [hEach]
  obtain ⟨i,hi⟩ := hCover x
  rw [Finset.sum_eq_single i]
  · have h : (A.restrictValue (S i) (hS i)).value (ω,x) = A.value (ω,x) := by
      change (S i).indicator (fun z ↦ A.value (ω,z)) x = A.value (ω,x)
      exact indicator_of_mem hi _
    rw [h]
  · intro j _ hji
    have h : x ∉ S j := fun hj ↦ disjoint_left.1 (hDis hji) hj hi
    rw [A.restrictValue_zero_outside (S j) (hS j) ω h,Complex.ofReal_zero,zero_mul]
  · exact fun h ↦ False.elim (h (Finset.mem_univ _))

end ScreeningPotentialSection

def physicalScreeningPrefixSection {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (m : ℝ) (hm : 0 < m) (U : ScreeningPotentialSection Ω) (q : Fin (n+1) → ScreeningRadius) :
    ScreeningPotentialSection (Ω × (Fin (n+1) → UnitTorusCandidate)) :=
  (physicalScreeningOnProduct m hm U (q ∘ Fin.castSucc)).reindex
    (Prod.fst ∘ screeningLastView) (measurable_fst.comp measurable_screeningLastView)

def physicalScreeningLastJumpSection {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (m : ℝ) (hm : 0 < m) (U : ScreeningPotentialSection Ω) (q : Fin (n+1) → ScreeningRadius) :
    ScreeningPotentialSection (Ω × (Fin (n+1) → UnitTorusCandidate)) :=
  (physicalScreeningPrefixSection m hm U q).incrementSection m hm (q (Fin.last n))
    (Prod.snd ∘ screeningLastView) (measurable_snd.comp measurable_screeningLastView)

theorem physicalScreeningLastJumpSection_value {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (m : ℝ) (hm : 0 < m) (U : ScreeningPotentialSection Ω) (q : Fin (n+1) → ScreeningRadius)
    (p : Ω × (Fin (n+1) → UnitTorusCandidate)) (x : UnitTorus) :
    (physicalScreeningLastJumpSection m hm U q).value (p,x) = physicalScreeningLastJump m hm U q p x :=
  rfl

theorem physicalScreeningPrefixSection_operator_sub_final {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (m : ℝ) (hm : 0 < m) (U : ScreeningPotentialSection Ω)
    (q : Fin (n+1) → ScreeningRadius) (p : Ω × (Fin (n+1) → UnitTorusCandidate)) :
    (physicalScreeningPrefixSection m hm U q).operator p - (physicalScreeningOnProduct m hm U q).operator p =
      (physicalScreeningLastJumpSection m hm U q).operator p := by
  have h : (physicalScreeningOnProduct m hm U q).operator p =
      (physicalScreeningPrefixSection m hm U q).operator p -
        (physicalScreeningLastJumpSection m hm U q).operator p := by
    rw [physicalScreeningOnProduct_succ]
    exact ScreeningPotentialSection.advance_operator (physicalScreeningPrefixSection m hm U q) m hm
      (q (Fin.last n)) (Prod.snd ∘ screeningLastView) (measurable_snd.comp measurable_screeningLastView) p
  rw [h,sub_sub_cancel]

theorem physicalScreeningOnProduct_operator_eq_prefix_sub_cellSum {Ω : Type*} [MeasurableSpace Ω]
    {N n : ℕ} (hN₀ : 0 < N) (m : ℝ) (hm : 0 < m) (U : ScreeningPotentialSection Ω)
    (q : Fin (n+1) → ScreeningRadius) (p : Ω × (Fin (n+1) → UnitTorusCandidate)) :
    let A := physicalScreeningLastJumpSection m hm U q
    (physicalScreeningOnProduct m hm U q).operator p = (physicalScreeningPrefixSection m hm U q).operator p -
      ∑ i : Fin 4 → Fin N, (A.restrictValue (unitCoarseGridSource N i)
        (measurableSet_unitCoarseGridSource N i)).operator p := by
  intro A
  obtain ⟨hDis,hCover⟩ := unitCoarseGrid_partition hN₀
  rw [A.sum_restrictValue_operator_eq (unitCoarseGridSource N) (measurableSet_unitCoarseGridSource N)
    hDis hCover p,physicalScreeningOnProduct_succ]
  exact ScreeningPotentialSection.advance_operator (physicalScreeningPrefixSection m hm U q) m hm
    (q (Fin.last n)) (Prod.snd ∘ screeningLastView) (measurable_snd.comp measurable_screeningLastView) p

end FixedMass
