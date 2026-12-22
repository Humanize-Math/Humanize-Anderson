import Critical.AnnulusEvenSums


noncomputable section
namespace Critical.Tangent.Even
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal
set_option maxHeartbeats 175000

variable {α H G : Type*} [MeasurableSpace α] [NormedAddCommGroup H] [NormedAddCommGroup G]
  {μ : Measure α} {p : ℕ} {f : α → H} {g : α → G} {B C : ℝ}

/-- A measurable majorant controls unrestricted Bochner means even when a
field is only known to be strongly measurable on the safe event. -/
def Capped (μ : Measure α) (p : ℕ) (f : α → H) (B : ℝ) : Prop :=
  ∃ Y : α → ℝ, Bound μ p Y B ∧ ∀ᵐ z ∂μ, ‖f z‖ ≤ Y z

theorem Bound.capped (h : Bound μ p f B) : Capped μ p f B :=
  ⟨_,h.norm,.of_forall fun _ => le_rfl⟩

namespace Capped

theorem pos (h : Capped μ p f B) : 0 ≤ B := h.choose_spec.1.pos

theorem mono (h : Capped μ p f B) (hc : B ≤ C) : Capped μ p f C :=
  ⟨_,h.choose_spec.1.mono hc,h.choose_spec.2⟩

theorem mono_measure (h : Capped μ p f B) {ν : Measure α} (hl : ν ≤ μ) :
    Capped ν p f B := ⟨_,h.choose_spec.1.mono_measure hl,ae_mono hl h.choose_spec.2⟩

theorem bound (h : Capped μ p f B) (hm : AEStronglyMeasurable f μ) : Bound μ p f B := by
  obtain ⟨Y,hY,hu⟩ := h
  refine hY.major hm ?_
  exact hu.mono fun z hz => hz.trans (le_abs_self (Y z))

theorem major (h : Capped μ p f B) (hu : ∀ᵐ z ∂μ, ‖g z‖ ≤ ‖f z‖) : Capped μ p g B :=
  ⟨_,h.choose_spec.1,hu.and h.choose_spec.2 |>.mono fun _ hz => hz.1.trans hz.2⟩

theorem weighted (h : Capped μ p f B) (hc : 0 ≤ C)
    (hu : ∀ᵐ z ∂μ, ‖g z‖ ≤ C*‖f z‖) : Capped μ p g (C*B) := by
  obtain ⟨Y,hY,ht⟩ := h
  have hh := hY.scale C
  rw [Real.norm_of_nonneg hc] at hh
  exact ⟨_,hh,(hu.and ht).mono fun _ hz => hz.1.trans (mul_le_mul_of_nonneg_left hz.2 hc)⟩

theorem split {F : Type*} [NormedAddCommGroup F] {v : α → F}
    (h : Capped μ p f B) (e : Capped μ p g C) (hp : p ≠ 0)
    (hu : ∀ᵐ z ∂μ, ‖v z‖ ≤ ‖f z‖ + ‖g z‖) : Capped μ p v (B+C) := by
  obtain ⟨Y,hY,ht⟩ := h
  obtain ⟨Z,hZ,hs⟩ := e
  refine ⟨_,hY.add hZ hp,?_⟩
  filter_upwards [ht,hs,hu] with z h₁ h₂ h₃
  exact h₃.trans (add_le_add h₁ h₂)

theorem sub {v : α → H} (h : Capped μ p f B) (e : Capped μ p v C) (hp : p ≠ 0) :
    Capped μ p (fun z => f z - v z) (B+C) :=
  h.split e hp (.of_forall fun _ => norm_sub_le _ _)

theorem add {v : α → H} (h : Capped μ p f B) (e : Capped μ p v C) (hp : p ≠ 0) :
    Capped μ p (fun z => f z + v z) (B+C) :=
  h.split e hp (.of_forall fun _ => norm_add_le _ _)

theorem mean [IsProbabilityMeasure μ] [NormedSpace ℝ H] (h : Capped μ p f B) (hp : p ≠ 0) :
    ‖∫ z, f z ∂μ‖ ≤ B := by
  by_cases hi : Integrable f μ
  · exact (h.bound hi.1).mean hp
  rw [integral_undef hi,norm_zero]
  exact h.pos

theorem center [IsProbabilityMeasure μ] [NormedSpace ℝ H] (h : Capped μ p f B) (hp : p ≠ 0) :
    Capped μ p (fun z => f z - ∫ b, f b ∂μ) (B+B) :=
  h.sub (Bound.constant (h.mean hp)).capped hp

end Capped
end Critical.Tangent.Even
