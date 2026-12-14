import FixedMass.ScreeningColouredRareCells
import Mathlib.Data.Finset.Powerset

/-! A fixed finite window has an exponential bound for several active
cells of the same colour. The exponent is multiplied by the number
of cells, as required in v9 §6. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

def rareCellCount {Ω I : Type*} (E : I → Set Ω) (J : Finset I) (ω : Ω) : ℕ := by
  classical
  exact (J.filter fun i => ω ∈ E i).card

theorem rareCellCount_ge_eq_biUnion {Ω I : Type*} (E : I → Set Ω) (J : Finset I) (K : ℕ) :
    {ω | K ≤ rareCellCount E J ω} = ⋃ A ∈ J.powersetCard K, ⋂ i ∈ A, E i := by
  classical
  ext ω
  simp only [mem_setOf_eq,mem_iUnion,mem_iInter,Finset.mem_powersetCard]
  constructor
  · intro h
    obtain ⟨A,hA,hK⟩ := Finset.exists_subset_card_eq h
    refine ⟨A,⟨fun i hi => (Finset.mem_filter.mp (hA hi)).1,hK⟩,
      fun i hi => (Finset.mem_filter.mp (hA hi)).2⟩
  · rintro ⟨A,⟨hSub,hK⟩,hE⟩
    rw [← hK]
    exact Finset.card_le_card fun i hi => Finset.mem_filter.mpr ⟨hSub hi,hE i hi⟩

theorem measurableSet_rareCellCount_ge {Ω I : Type*} [MeasurableSpace Ω]
    (E : I → Set Ω) (hE : ∀ i, MeasurableSet (E i)) (J : Finset I) (K : ℕ) :
    MeasurableSet {ω | K ≤ rareCellCount E J ω} := by
  rw [rareCellCount_ge_eq_biUnion]
  exact MeasurableSet.biUnion (J.powersetCard K).countable_toSet fun A _ =>
    MeasurableSet.biInter A.countable_toSet fun i _ => hE i

theorem measure_rareCellCount_ge_of_indep {Ω I : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (E : I → Set Ω) (hE : ∀ i, MeasurableSet (E i))
    (hInd : iIndepSet E P) (J : Finset I) (K : ℕ) {a : ℝ≥0∞}
    (hProb : ∀ i ∈ J, P (E i) ≤ a) :
    P {ω | K ≤ rareCellCount E J ω} ≤ (Nat.choose J.card K : ℝ≥0∞)*a^K := by
  classical
  rw [rareCellCount_ge_eq_biUnion]
  refine (measure_biUnion_finset_le (J.powersetCard K) _).trans ?_
  have hInt := (iIndepSet_iff_meas_biInter hE).1 hInd
  calc
    (∑ A ∈ J.powersetCard K,P (⋂ i ∈ A,E i)) ≤ ∑ A ∈ J.powersetCard K,a^K := by
      apply Finset.sum_le_sum
      intro A hA
      obtain ⟨hSub,hK⟩ := Finset.mem_powersetCard.mp hA
      rw [hInt A,← hK,← Finset.prod_const]
      exact Finset.prod_le_prod' fun i hi => hProb i (hSub hi)
    _ = _ := by simp [Finset.card_powersetCard,nsmul_eq_mul]

theorem rareCellCount_mono {Ω I : Type*} (E F : I → Set Ω) (J : Finset I)
    (h : ∀ i ∈ J, E i ⊆ F i) (ω : Ω) : rareCellCount E J ω ≤ rareCellCount F J ω := by
  classical
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hJ,hω⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨hJ,h i hJ hω⟩

theorem measure_rareCellCount_ge_of_coloured_indep {Ω I C : Type*} [MeasurableSpace Ω]
    [Fintype C] [DecidableEq C] {P : Measure Ω} (E : I → Set Ω) (hE : ∀ i, MeasurableSet (E i))
    (c : I → C) (hInd : ∀ l, iIndepSet (fun i : {i // c i = l} => E i.1) P)
    (J : Finset I) (K : ℕ) {a : ℝ≥0∞}
    (hProb : ∀ i ∈ J, P (E i) ≤ a) :
    P {ω | Fintype.card C*(K-1)+1 ≤ rareCellCount E J ω} ≤
      ∑ l : C, (Nat.choose (J.subtype (fun i => c i = l)).card K : ℝ≥0∞)*a^K := by
  classical
  let Jc (l : C) := J.subtype (fun i => c i = l)
  let Ec (l : C) (i : {i // c i = l}) := E i.1
  have hCard (ω : Ω) : rareCellCount E J ω = ∑ l : C, rareCellCount (Ec l) (Jc l) ω := by
    let F := J.filter (fun i => ω ∈ E i)
    have h := Finset.card_eq_sum_card_fiberwise (f := c) (s := F) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)
    refine h.trans (Finset.sum_congr rfl fun l _ => ?_)
    have hF : (Jc l).filter (fun i => ω ∈ Ec l i) = F.subtype (fun i => c i = l) := by
      ext i
      simp [Ec,Jc,F,Finset.mem_subtype]
    change (F.filter (fun i => c i = l)).card = ((Jc l).filter (fun i => ω ∈ Ec l i)).card
    rw [hF,Finset.card_subtype]
  have hSub : {ω | Fintype.card C*(K-1)+1 ≤ rareCellCount E J ω} ⊆
      ⋃ l : C, {ω | K ≤ rareCellCount (Ec l) (Jc l) ω} := by
    intro ω hω
    by_contra hn
    have hEach (l : C) : rareCellCount (Ec l) (Jc l) ω ≤ K-1 := by
      by_contra h
      exact hn (mem_iUnion.mpr ⟨l,show K ≤ rareCellCount (Ec l) (Jc l) ω by omega⟩)
    have h := Finset.sum_le_sum (s := Finset.univ) (fun l _ => hEach l)
    rw [← hCard,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
    exact Nat.not_succ_le_self _ (hω.trans h)
  refine (measure_mono hSub).trans ((measure_iUnion_fintype_le P _).trans ?_)
  apply Finset.sum_le_sum
  intro l _
  exact measure_rareCellCount_ge_of_indep (Ec l) (fun i => hE i.1) (hInd l) (Jc l) K
    (fun i hi => hProb i.1 (Finset.mem_subtype.mp hi))

end FixedMass
