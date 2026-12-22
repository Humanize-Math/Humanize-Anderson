import Critical.ContactClusterCenter
import Critical.ContactClusterIdentity

/-! The four marked entries use the same local constants. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Alarm Alarm.Mass
open Stay.Source.EndpointKernel Cluster
open scoped FixedMass ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 470000

variable {Z : Type} [MeasurableSpace Z] {j : ℕ} {w c A C : ℝ} {K : Tape j → Edge → ℂ}
  (Q : ProbabilityMeasure Z) (T : Z → Tape j)


namespace Cluster

def starts (t : Four) : Fin 4 → UnitTorus := ![t.1.1.1,t.1.2.1,t.2.1.1,t.2.2.1]
def ends (t : Four) : Fin 4 → UnitTorus := ![t.1.1.2,t.1.2.2,t.2.1.2,t.2.2.2]

def entries (K : Tape j → Edge → ℂ) (t : Four) : Fin 4 → Tape j → ℂ :=
  ![fun z => conj (K z t.1.1),fun z => conj (K z t.1.2),
    fun z => K z t.2.1,fun z => K z t.2.2]

theorem four_slots (h : LocalKernel K w A C c) (hw : 0 < w) (t : Four) :
    Slots (entries K t) (starts t) (ends t) w (A*w) (C/w^4) c := by
  constructor
  · intro i
    fin_cases i
    · exact Complex.continuous_conj.measurable.comp (h.meas _)
    · exact Complex.continuous_conj.measurable.comp (h.meas _)
    · exact h.meas _
    · exact h.meas _
  · intro i z
    have he : ‖entries K t i z‖ = ‖K z (starts t i,ends t i)‖ := by
      fin_cases i
      · exact Complex.norm_conj (K z t.1.1)
      · exact Complex.norm_conj (K z t.1.2)
      · rfl
      · rfl
    rw [he]
    exact h.slope hw z _ _
  · intro R hr i z u hx
    have he : ‖entries K t i z - entries K t i u‖ =
        ‖K z (starts t i,ends t i) - K u (starts t i,ends t i)‖ := by
      have hh (a b : ℂ) : ‖conj a - conj b‖ = ‖a-b‖ := by rw [← map_sub,Complex.norm_conj]
      fin_cases i
      · exact hh (K z t.1.1) (K u t.1.1)
      · exact hh (K z t.1.2) (K u t.1.2)
      · rfl
      · rfl
    rw [he,div_mul_eq_mul_div,le_div_iff₀' (by positivity)]
    exact h.localize hr hx _

theorem connected_eq (h : LocalKernel K w A C c) (hw : 0 < w) (hc : 0 < c) (hC : 0 ≤ C)
    (ht : Measurable T) (t : Four) :
    truncated Q (centeredRead Q T K ∘ T) t =
      uvOrderedCumulant (Q : Measure Z) (fun i z => entries (centeredRead Q T K) t i (T z)) := by
  have hh := h.centered Q T hw hC ht
  refine (identity (Q := Q) (F := centeredRead Q T K ∘ T) (h := hh.bound T hw hc (by positivity) ht) (hz := h.zero_avg Q T hw hc hC ht) t).trans ?_
  congr 1
  funext i z
  fin_cases i <;> rfl

end Cluster
end Critical.Shield.Method
