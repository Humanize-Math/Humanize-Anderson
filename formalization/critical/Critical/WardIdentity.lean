import Critical.WardSplit

/-! The marked product identity is preserved by complexification
of any one of the unmarked slots. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Ward
open PAM4D FixedMass MeasureTheory
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 150000
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {J : Type} [DecidableEq J] {s : Finset J} {j : J}
  {F G H : J → Ω → ℂ} {A B D : Ω → ℂ}

def summand (μ : Measure Ω) (A : Ω → ℂ) (F : J → Ω → ℂ) (s : Finset J) (l : J) :=
  (∫ x, Ward.tested A F {l} x ∂μ) * (∫ x, slots F (s.erase l) x ∂μ)

structure Identity (μ : Measure Ω) (A : Ω → ℂ) (F : J → Ω → ℂ) : Prop where
  plain : ∀ s, Integrable (slots F s) μ
  marked : ∀ s, Integrable (Ward.tested A F s) μ
  ward : ∀ s, (∫ x, Ward.tested A F s x ∂μ) = ∑ l ∈ s, summand μ A F s l

omit [MeasurableSpace Ω] [DecidableEq J] in
theorem Split.ignore (h : Split j F G H) (hj : j ∉ s) (A : Ω → ℂ) :
    Ward.tested A H s = Ward.tested A F s ∧ Ward.tested A H s = Ward.tested A G s := by
  obtain ⟨hf,hg⟩ := h.miss hj
  unfold Ward.tested
  exact ⟨by rw [hf],by rw [hg]⟩

theorem Split.step (h : Split j F G H) (hf : Identity μ A F) (hg : Identity μ A G)
    (hj : j ∈ s) (l : J) :
    summand μ A H s l = summand μ A F s l + Complex.I * summand μ A G s l := by
  unfold summand
  by_cases hl : l = j
  · subst l
    obtain ⟨h₁,h₂⟩ := h.miss (Finset.not_mem_erase j s)
    rw [h.tested (Finset.mem_singleton_self j),
      (mix_integral (hf.marked _) (hg.marked _)).2,← h₁,← h₂]
    ring
  obtain ⟨h₁,h₂⟩ := h.ignore (show j ∉ ({l}:Finset J) by simp [Ne.symm hl]) A
  rw [h.hit (Finset.mem_erase.mpr ⟨Ne.symm hl,hj⟩),
    (mix_integral (hf.plain _) (hg.plain _)).2,← h₁,← h₂]
  ring

theorem Split.combine (h : Split j F G H) (hf : Identity μ A F) (hg : Identity μ A G) :
    Identity μ A H := by
  constructor
  · intro s
    by_cases hj : j ∈ s
    · rw [h.hit hj]
      exact (mix_integral (hf.plain _) (hg.plain _)).1
    rw [(h.miss hj).1]
    exact hf.plain _
  · intro s
    by_cases hj : j ∈ s
    · rw [h.tested hj]
      exact (mix_integral (hf.marked _) (hg.marked _)).1
    rw [(h.ignore hj A).1]
    exact hf.marked _
  intro s
  by_cases hj : j ∈ s
  · rw [h.tested hj,(mix_integral (hf.marked _) (hg.marked _)).2,
      hf.ward,hg.ward,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => (h.step hf hg hj l).symm
  rw [(h.ignore hj A).1,hf.ward]
  refine Finset.sum_congr rfl fun l hl => ?_
  have h₀ : j ∉ ({l}:Finset J) := by
    simp only [Finset.mem_singleton]
    exact fun h => hj (h.symm ▸ hl)
  unfold summand
  rw [(h.ignore h₀ A).1,(h.miss (show j ∉ s.erase l from fun he =>
    hj (Finset.mem_of_mem_erase he))).1]

end Critical.Trajectory.FirstContact.Outer.Ward
