import Critical.TangentThirdQuart

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance r3ClipFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance r3ClipTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}


open Modulation ProbabilityTheory
namespace Residual
open Tangent.Cubic (avg)
local notation "τ₃" => Tangent.Cubic.triple
variable {Z F G J : Ω → ℂ} {L E t w : ℝ}

theorem Quart.dom {f : Ω → ℝ} (h : Modulation.Energy P f B) (ha : 0 ≤ A)
    (hm : Measurable X) (hb : B ≤ A^2) (he : ∀ z, ‖X z‖^2 ≤ f z) : Quart P X A := by
  have hh (z) := pow_le_pow_left₀ (sq_nonneg _) (he z) 2
  have h₁ : Integrable (fun z => (‖X z‖^2)^2) μ := h.int.mono'
    ((hm.norm.pow_const _).pow_const _).aestronglyMeasurable
    (.of_forall fun z => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hh z)
  exact ⟨ha,hm,sq_nonneg _,fun z => sq_nonneg _,hm.norm.pow_const _,h₁,
    (integral_mono h₁ h.int hh).trans (h.bound.trans (pow_le_pow_left₀ h.pos hb 2))⟩

def shrinkSlot (r : ℝ) (x : ℂ) : ℂ := if ‖x‖ ≤ r then x else 0

theorem shrink_meas (r : ℝ) : Measurable (shrinkSlot r) :=
  Measurable.ite (measurableSet_le measurable_id.norm measurable_const) measurable_id measurable_const

private theorem shrink_norm (hr : 0 ≤ r) (x y : ℂ) :
    ‖shrinkSlot r y‖^2 ≤ ‖x‖^2 + 2*r*‖x-y‖ := by
  rw [shrinkSlot]
  split
  · rename_i h
    have hh := mul_le_mul_of_nonneg_left (norm_sub_norm_le y x) (norm_nonneg y)
    rw [norm_sub_rev] at hh
    nlinarith only [hh,sq_nonneg (‖x‖-‖y‖),mul_le_mul_of_nonneg_right h (norm_nonneg (x-y))]
  rw [norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
  positivity

private theorem shrink_error (hr : 0 ≤ r) (x y : ℂ) :
    r*‖x-shrinkSlot r y‖ ≤ r*‖x-y‖ + ‖x‖^2 := by
  rw [shrinkSlot]
  split
  · exact le_add_of_nonneg_right (sq_nonneg _)
  rename_i h
  rw [sub_zero]
  rcases le_total r ‖x‖ with hr'|hr'
  · exact (mul_le_mul_of_nonneg_right hr' (norm_nonneg _)).trans
      (by rw [sq]; exact le_add_of_nonneg_left (by positivity))
  have he := norm_sub_norm_le y x
  rw [norm_sub_rev] at he
  -- In the transition region x can be just below the clipping radius.
  nlinarith only [mul_le_mul_of_nonneg_left (not_le.mp h).le (norm_nonneg x),
    mul_le_mul_of_nonneg_left he (norm_nonneg x),
    mul_le_mul_of_nonneg_right hr' (norm_nonneg (x-y))]

theorem Quart.shorten (h : Quart P X A) (ha : 0 < A) (ht : 0 < t) (ht' : t ≤ 1)
    (hy : Measurable Y) (k : RMS P (X-Y) (A*t^2)) :
    Quart P (shrinkSlot (A/t) ∘ Y) (2*A) ∧
    RMS P (X-shrinkSlot (A/t) ∘ Y) (2*A*t) := by
  have hs := (shrink_meas (A/t)).comp hy
  constructor
  · refine Quart.dom (h.energy.add (k.energy.scale (by positivity : 0 ≤ 2*(A/t))))
      (by positivity) hs ?_ (fun z => shrink_norm (by positivity) (X z) (Y z))
    rw [show 2*(A/t)*(A*t^2) = 2*A^2*t by field_simp;ring]
    linarith only [mul_le_of_le_one_right (sq_nonneg A) ht',sq_nonneg A]
  · refine second_of ((k.energy.scale (by positivity : 0 ≤ A/t)).add h.energy)
      (h.meas.sub hs) (fun z => shrink_error (by positivity) (X z) (Y z)) (by positivity)
      ?_
    rw [show (A/t)*(A*t^2) = A^2*t by field_simp;ring,
      show (A/t)*(2*A*t) = 2*A^2 by field_simp;ring]
    linarith only [mul_le_of_le_one_right (sq_nonneg A) ht']

end Residual
end Critical.Trajectory.FirstContact.Outer
