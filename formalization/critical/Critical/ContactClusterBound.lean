import Critical.ContactClusterWeight

/-! The ordered four-variable bound in the units of the contact kernel. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Alarm Alarm.Mass
open Stay.Source.EndpointKernel Cluster
open scoped FixedMass ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 470000

variable {Z : Type} [MeasurableSpace Z] {j : ℕ} {w c A C : ℝ} {K : Tape j → Edge → ℂ}
  (Q : ProbabilityMeasure Z) (T : Z → Tape j)



theorem LocalKernel.clusters (h : LocalKernel K w A C c) (hw : 0 < w)
    (hc : 0 < c) (hC : 0 ≤ C) (ha : 0 < A) (ht : Measurable T)
    (hs : SpatialSplit (Q : Measure Z) T (A*w)) :
    Clusters Q (centeredRead Q T K ∘ T) w
      (c/Slots.span (Fin 4)/(7*254)) (Slots.prefactor (Fin 4) A c * (2*C)^4) := by
  intro x p r
  let t : Four := (((0,x),p),r)
  have he := Slots.span_pos (Fin 4)
  obtain ⟨i,hi⟩ := farthest hw (div_pos hc he) x p r
  have hh := four_slots (h.centered Q T hw hC ht) hw t
  have hf := hh.every hw hc (by positivity) ha hs ht i.1 0 i.2 true
  have hn := Slots.prefactor_nonneg (Fin 4) A c
  rw [connected_eq Q T h hw hc hC ht]
  refine (mul_le_mul_of_nonneg_left hf (pow_nonneg hw.le 16)).trans ?_
  change w^16*(Slots.prefactor (Fin 4) A c*(2*C/w^4)^(Fintype.card (Fin 4))*
    Real.exp (-(c/Slots.span (Fin 4)*(dist (endpoint t i) 0/w)))) ≤ _
  rw [Fintype.card_fin,← mul_assoc,show w^16*(Slots.prefactor (Fin 4) A c*(2*C/w^4)^4) =
    Slots.prefactor (Fin 4) A c*(2*C)^4 by field_simp; ring]
  exact mul_le_mul_of_nonneg_left hi (by positivity)

end Critical.Shield.Method
