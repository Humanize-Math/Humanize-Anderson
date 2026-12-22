import PaperAlignment.EarlierFocusedPenalty

noncomputable section
namespace Critical.Tangent.Even.Pieces.Twin
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory
variable {α : Type} {m : MeasurableSpace α} [m₀ : MeasurableSpace α] [StandardBorelSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {hm : m ≤ m₀}
    {X : α → ℂ} {Y : α × α → ℂ} {p : ℕ} {a r : ℝ}


variable {A b H B : ℝ} {S : Set α}

theorem jump_transfer (hm : m ≤ m₀)
    (hA : 1 ≤ A) (hH : 0 ≤ H) (hS : MeasurableSet S)
    (hs : μ.real Sᶜ ≤ Real.exp (-256*((b+B+60)*A)))
    (hX : Bound μ 256 X (Real.exp ((b+56)*A)*H)) :
    (Bound (μ.restrict S) 128 X r → Bound μ 128 X (r+Real.exp (-(B+2)*A)*H)) ∧
    ((∃ V : α → ℂ, Measurable[m] V ∧ Bound (μ.restrict S) 128 (fun z => X z - V z) a) →
      Bound μ 128 (fun z => X z - (μ[X | m]) z) (2*a+Real.exp (-(B+2)*A)*H)) := by
  let D := Real.exp (-B*A)*H
  have hD : 0 ≤ D := by unfold D;positivity
  have he : Real.exp ((b+B+56)*A)*D = Real.exp ((b+56)*A)*H := by
    unfold D
    rw [←mul_assoc,←Real.exp_add]
    ring_nf
  have he' : Real.exp (-2*A)*D = Real.exp (-(B+2)*A)*H := by
    unfold D
    rw [←mul_assoc,←Real.exp_add]
    ring_nf
  rw [←he] at hX
  rw [←he']
  constructor
  · intro h
    refine jump_point_transfer (hm:=hm) hA hD hS hs hX ?_
    have h₀ := (h.indicator hS).lift _ (first μ hm)
    refine (h₀.capped.mono_measure Measure.restrict_le_self).major ?_
    filter_upwards [ae_restrict_mem (hS.prod hS)] with z hz
    change ‖X z.1‖ ≤ ‖S.indicator X z.1‖
    rw [indicator_of_mem hz.1]
  rintro ⟨V,hV,h⟩
  refine jump_local_transfer (hm:=hm) hA hD hS hs hX ?_
  have h₀ := h.indicator hS
  have h₁ := (h₀.lift _ (first μ hm)).sub (h₀.lift _ (second μ hm)) (by decide)
  rw [←two_mul] at h₁
  refine (h₁.capped.mono_measure Measure.restrict_le_self).major ?_
  filter_upwards [ae_restrict_mem (hS.prod hS),ae_restrict_of_ae (same μ hm hV)] with z hz he
  let Y := S.indicator (fun z => X z - V z)
  change ‖X z.1 - X z.2‖ ≤ ‖Y z.1 - Y z.2‖
  unfold Y
  rw [indicator_of_mem hz.1,indicator_of_mem hz.2,he,sub_sub_sub_cancel_right]

theorem jump_cond_cost (hm : m ≤ m₀) (h : Bound μ 128 X r) :
    Bound μ 128 (fun z => X z - (μ[X | m]) z) (2*r) := by
  have h₀ := (h.lift _ (first μ hm)).sub (h.lift _ (second μ hm)) (by decide)
  rw [←two_mul] at h₀
  exact jump_residual h₀ (by decide) (h.integral (by decide))

end Critical.Tangent.Even.Pieces.Twin