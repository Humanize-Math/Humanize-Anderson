import PaperAlignment.PowerOrderSlot

/-! Any finite order of marked cumulant is invariant under the same
admissible infinitesimal motion in all slots. -/
noncomputable section
namespace Critical.Tangent.Cubic
open MeasureTheory PAM4D
open scoped ENNReal Classical
set_option maxHeartbeats 880000
variable {Ω ι : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {X Y : ι → Slot Ω} {S : Slot Ω → Slot Ω → Prop}

structure PreservesSlots (μ : Measure Ω) (S : Slot Ω → Slot Ω → Prop) : Prop where
  value : ∀ {a b}, S a b → a.value = b.value
  left : ∀ {a b}, S a b → Admissible μ a
  correct : ∀ {a b}, S a b → Admissible μ b ∧ avg μ a.tangent = avg μ b.tangent
  merge : ∀ {a b d e}, S a b → S d e → S (twin a d) (twin b e)

variable [Fintype ι]
local instance markedPartitions : Fintype (Setoid ι) := diagramPartitionsFintype ι
local instance markedQuotient (p : Setoid ι) : Fintype (Quotient p) := Fintype.ofFinite _

/-- Replace one argument by its tangent and sum over all positions. -/
def markedCumulant (μ : Measure Ω) (X : ι → Slot Ω) : ℂ :=
  ∑ i, uvOrderedCumulant μ (atMark X i)

theorem markedCumulant_eq_update (μ : Measure Ω) (X : ι → Slot Ω) :
    markedCumulant μ X =
      ∑ i, uvOrderedCumulant μ (Function.update (fun j => (X j).value) i (X i).tangent) := by
  refine Finset.sum_congr rfl fun i _ => congrArg (uvOrderedCumulant μ) (funext fun j => ?_)
  by_cases h : j = i
  · subst j; simp [atMark]
  simp [atMark,h]

private def blockMoment (μ : Measure Ω) (p : Setoid ι) (b : Quotient p) (e : ι → Ω → ℂ) :=
  ∫ z, ∏ i : UVDependentBlock p b, e i.1 z ∂μ

private theorem slot_factor (μ : Measure Ω) (p : Setoid ι) (b : Quotient p)
    (X : ι → Slot Ω) (i : UVDependentBlock p b) :
    (∏ c : Quotient p, blockMoment μ p c (atMark X i.1)) =
      (∏ c ∈ Finset.univ.erase b, blockMoment μ p c (fun j => (X j).value)) *
      blockMoment μ p b (atMark X i.1) := by
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ b)]
  refine congrArg (· * blockMoment μ p b (atMark X i.1)) (Finset.prod_congr rfl ?_)
  intro c hc
  apply integral_congr_ae
  refine .of_forall fun z => Finset.prod_congr rfl fun j _ => ?_
  have hne : j.1 ≠ i.1 := by
    intro he
    exact (Finset.ne_of_mem_erase hc) (j.2.symm.trans ((congrArg (Quotient.mk p) he).trans i.2))
  simp [atMark,hne]

private theorem marked_block [IsFiniteMeasure μ] (p : Setoid ι) (b : Quotient p)
    (hx : ∀ i, Admissible μ (X i)) :
    avg μ (productSlot (fun i : UVDependentBlock p b => X i.1) Finset.univ).tangent =
      ∑ i : UVDependentBlock p b, blockMoment μ p b (atMark X i.1) := by
  rw [marked_average (X:=fun i : UVDependentBlock p b => X i.1) (fun i => hx i.1)]
  refine Finset.sum_congr rfl fun i _ => integral_congr_ae ?_
  refine .of_forall fun z => Finset.prod_congr rfl fun j _ => ?_
  by_cases he : j = i
  · subst j; simp [atMark]
  have hv : j.1 ≠ i.1 := fun e => he (Subtype.ext e)
  simp [atMark,he,hv]

theorem PreservesSlots.marked [IsFiniteMeasure μ] (h : PreservesSlots μ S)
    (hxy : ∀ i, S (X i) (Y i)) :
    markedCumulant μ X = markedCumulant μ Y := by
  unfold markedCumulant uvOrderedCumulant
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.mul_sum,← Finset.mul_sum]
  apply congrArg ((diagramPartitionWeight p : ℂ) * ·)
  let F (Z : ι → Slot Ω) (i : ι) := ∏ b : Quotient p, blockMoment μ p b (atMark Z i)
  let e := Equiv.sigmaFiberEquiv (Quotient.mk p)
  change (∑ i, F X i) = ∑ i, F Y i
  rw [← e.sum_comp (F X),← e.sum_comp (F Y),Fintype.sum_sigma,Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun b _ => ?_
  change (∑ i : UVDependentBlock p b, F X i.1) = ∑ i : UVDependentBlock p b, F Y i.1
  unfold F
  simp_rw [slot_factor μ p b X,slot_factor μ p b Y]
  rw [← Finset.mul_sum,← Finset.mul_sum,← marked_block p b (fun i => h.left (hxy i)),
    ← marked_block p b (fun i => (h.correct (hxy i)).1)]
  have he : (fun i => (X i).value) = (fun i => (Y i).value) := funext fun i => h.value (hxy i)
  rw [he]
  refine congrArg (_ * ·) (h.correct (product_relation h.merge
    (fun i : UVDependentBlock p b => hxy i.1) _ ?_)).2
  exact ⟨⟨b.out,Quotient.out_eq b⟩,Finset.mem_univ _⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {U v : Ω → E} {c : ℂ}

theorem Rotation.marked [IsFiniteMeasure μ] (hs : StationaryDerivative μ v U)
    (hxy : ∀ i, Rotation μ U v c (X i) (Y i)) :
    markedCumulant μ X = markedCumulant μ Y :=
  PreservesSlots.marked (S:=Rotation μ U v c)
    ⟨fun h => h.value,fun h => h.1,fun h => h.correct hs, fun h k => h.merge k⟩ hxy

end Critical.Tangent.Cubic

