import Critical.TangentFlowSpacePairSlot
import FixedMass.CumulantIndependentSplit

/-! Products of admissible slots, with precisely one marked factor.
We need integrability of each marked term separately before exchanging
its integral with the finite sum over all positions. -/
noncomputable section
namespace Critical.Tangent.Cubic
open MeasureTheory PAM4D
open scoped ENNReal Classical
set_option maxHeartbeats 670000
variable {Ω ι : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {X Y : ι → Slot Ω} {S : Slot Ω → Slot Ω → Prop}

def atMark (X : ι → Slot Ω) (i j : ι) : Ω → ℂ :=
  if j = i then (X j).tangent else (X j).value

def productSlot (X : ι → Slot Ω) (s : Finset ι) : Slot Ω :=
  ⟨fun z => ∏ i ∈ s, (X i).value z,
    fun z => ∑ i ∈ s, ∏ j ∈ s, atMark X i j z⟩

omit [MeasurableSpace Ω] in
private theorem product_insert (X : ι → Slot Ω) {i : ι} {s : Finset ι} (hi : i ∉ s) :
    productSlot X (insert i s) = twin (X i) (productSlot X s) := by
  unfold productSlot twin
  congr 1
  · funext z
    simp only [Finset.prod_insert hi,Pi.mul_apply]
  funext z
  simp only [Finset.sum_insert hi,Finset.prod_insert hi,Pi.mul_apply,Pi.add_apply,Finset.mul_sum]
  congr 1
  · have hh (j) (hj : j ∈ s) : atMark X i j z = (X j).value z := by
      have h : j ≠ i := fun e => hi (e ▸ hj)
      simp [atMark,h]
    rw [Finset.prod_congr rfl hh]
    simp [atMark]
  exact Finset.sum_congr rfl fun j hj => by
    have h : i ≠ j := fun e => hi (e ▸ hj)
    simp [atMark,h]

omit [MeasurableSpace Ω] in
theorem product_relation (merge : ∀ {a b d e}, S a b → S d e → S (twin a d) (twin b e))
    (h : ∀ i, S (X i) (Y i)) (s : Finset ι) (hne : s.Nonempty) :
    S (productSlot X s) (productSlot Y s) := by
  induction s using Finset.induction_on with
  | empty => simp at hne
  | @insert i s hi ih =>
    rcases s.eq_empty_or_nonempty with h₀|hs
    · subst s
      simpa [productSlot,atMark] using h i
    rw [product_insert X hi,product_insert Y hi]
    exact merge (h i) (ih hs)

private theorem plain_top [IsFiniteMeasure μ] (hx : ∀ i, Admissible μ (X i)) (s : Finset ι) :
    MemLp (fun z => ∏ j ∈ s, (X j).value z) ∞ μ := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact memLp_const _
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact ih.mul (hx i).bounded

theorem marked_integrable [IsFiniteMeasure μ] (hx : ∀ i, Admissible μ (X i)) (s : Finset ι)
    (i : ι) (hi : i ∈ s) : Integrable (fun z => ∏ j ∈ s, atMark X i j z) μ := by
  have he : (fun z => ∏ j ∈ s, atMark X i j z) =
      fun z => (X i).tangent z * ∏ j ∈ s.erase i, (X j).value z := by
    funext z
    rw [← Finset.mul_prod_erase s (fun j => atMark X i j z) hi]
    have hh (j) (hj : j ∈ s.erase i) : atMark X i j z = (X j).value z := by
      simp [atMark,(Finset.mem_erase.mp hj).1]
    rw [Finset.prod_congr rfl hh]
    simp [atMark]
  rw [he]
  exact (hx i).finite.mul_of_top_left (plain_top hx _)

theorem marked_average [IsFiniteMeasure μ] (hx : ∀ i, Admissible μ (X i)) (s : Finset ι) :
    avg μ (productSlot X s).tangent =
      ∑ i ∈ s, ∫ z, ∏ j ∈ s, atMark X i j z ∂μ :=
  integral_finset_sum s (marked_integrable hx s)

end Critical.Tangent.Cubic

