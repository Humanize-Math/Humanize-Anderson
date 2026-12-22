import Critical.AnnulusFreeJoint

/-! Exact reconstruction by averaging over the two colors of the boxes.
The factors of a retained pair use disjoint sets of boxes. -/
noncomputable section
namespace Critical.Tangent.FreeSum
set_option maxHeartbeats 440000

variable {ι κ ζ Ω : Type*} [DecidableEq ζ]
  {p l r : Finset ζ}

def chosen (p l r : Finset ζ) := p.powerset.filter (fun a => l ⊆ a ∧ Disjoint r a)

theorem chosen_card (hl : l ⊆ p) (hd : Disjoint l r) :
    (chosen p l r).card = 2 ^ (p \ (l ∪ r)).card := by
  rw [← Finset.card_powerset]
  refine Finset.card_bij' (fun a _ => a \ l) (fun u _ => u ∪ l) ?_ ?_ ?_ ?_
  · intro a ha
    obtain ⟨h₁,_,h₂⟩ := Finset.mem_filter.mp ha
    apply Finset.mem_powerset.mpr
    intro x hx
    obtain ⟨ha',hx⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_powerset.mp h₁ ha',
      fun h => (Finset.mem_union.mp h).elim hx
        (fun hr => Finset.disjoint_left.mp h₂ hr ha')⟩
  · intro u hu
    have hh := Finset.mem_powerset.mp hu
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr (Finset.union_subset
      (Finset.Subset.trans hh Finset.sdiff_subset) hl),Finset.subset_union_right,?_⟩
    refine Finset.disjoint_left.mpr ?_
    intro x hx he
    rcases Finset.mem_union.mp he with hi|hi
    · exact (Finset.mem_sdiff.mp (hh hi)).2 (Finset.mem_union_right l hx)
    exact Finset.disjoint_left.mp hd hi hx
  · intro a ha
    have hh := (Finset.mem_filter.mp ha).2.1
    exact Finset.sdiff_union_of_subset hh
  · intro u hu
    have hh := Finset.mem_powerset.mp hu
    ext x
    simp only [Finset.mem_sdiff,Finset.mem_union]
    exact ⟨fun h => h.1.resolve_right h.2,fun hx =>
      ⟨Or.inl hx,fun hi => (Finset.mem_sdiff.mp (hh hx)).2 (Finset.mem_union_left r hi)⟩⟩

def toll (l r : Finset ζ) : ℝ := 2 ^ (l.card+r.card)

theorem exact_toll (hl : l ⊆ p) (hr : r ⊆ p) (hd : Disjoint l r) :
    ((chosen p l r).card : ℝ)*toll l r = (p.powerset.card:ℝ) := by
  have ha := Finset.sdiff_union_of_subset (Finset.union_subset hl hr)
  have he : (p \ (l ∪ r)).card + (l.card+r.card) = p.card := by
    rw [← Finset.card_union_of_disjoint hd,← Finset.card_union_of_disjoint
      (Finset.sdiff_disjoint),ha]
  rw [chosen_card hl hd,toll,Finset.card_powerset]
  push_cast
  rw [← pow_add,he]

def red (s : Finset ι) (u : ι → Finset ζ) (a : Finset ζ) :=
  s.filter (fun i => u i ⊆ a)

def blue (t : Finset κ) (v : κ → Finset ζ) (a : Finset ζ) :=
  t.filter (fun j => Disjoint (v j) a)

def adjusted (u : ι → Finset ζ) (v : κ → Finset ζ) (a : ι → κ → ℝ)
    (i : ι) (j : κ) : ℝ := toll (u i) (v j) * a i j

private theorem gate_sum (t : Finset κ) (e : Prop) [Decidable e] (f : κ → ℝ) :
    (if e then ∑ j ∈ t, f j else 0) = ∑ j ∈ t, if e then f j else 0 := by
  by_cases he : e <;> simp [he]

theorem recover (s : Finset ι) (t : Finset κ) (u : ι → Finset ζ) (v : κ → Finset ζ)
    (a : ι → κ → ℝ) (F : ι → Ω → ℝ) (G : κ → Ω → ℝ)
    (hu : ∀ i ∈ s, u i ⊆ p) (hv : ∀ j ∈ t, v j ⊆ p)
    (hd : ∀ i ∈ s, ∀ j ∈ t, a i j ≠ 0 → Disjoint (u i) (v j)) :
    (∑ A ∈ p.powerset, array (red s u A) (blue t v A) (adjusted u v a) F G) =
      (p.powerset.card:ℝ) • array s t a F G := by
  funext z
  simp only [array,red,blue,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_filter]
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i hi
  simp_rw [gate_sum]
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j hj
  by_cases ha : a i j = 0
  · simp [adjusted,ha]
  simp_rw [← ite_and,← Finset.sum_filter]
  rw [Finset.sum_const,nsmul_eq_mul,adjusted,← exact_toll (hu i hi) (hv j hj) (hd i hi j hj ha)]
  unfold chosen
  ring

end Critical.Tangent.FreeSum
