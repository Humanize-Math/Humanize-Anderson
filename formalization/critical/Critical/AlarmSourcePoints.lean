import Critical.AlarmSourceTerm

/-! Spatially integrated physical expressions for the quadratic and cubic driving terms. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Set ShortTest
open scoped FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2

set_option maxHeartbeats 920000

variable {Z : Type} [MeasurableSpace Z] (μ : Measure Z) [IsProbabilityMeasure μ]

variable {V D : Z → UnitTorusOperator}

def twoForce (V D : Z → UnitTorusOperator) (x : ℝ) (p q : UnitTorus) :=
  ∫ z, evaluation μ V x z p * conj (evaluation μ D x z q) +
    evaluation μ D x z p * conj (evaluation μ V x z q) ∂μ

def threeForce (V D : Z → UnitTorusOperator) (x : ℝ) (p q : UnitTorus) :=
  ∫ z, (centeredMode μ V z:ℂ) * (evaluation μ V x z p * conj (evaluation μ D x z q) +
    evaluation μ D x z p * conj (evaluation μ V x z q)) +
    (centeredMode μ D z:ℂ) * (evaluation μ V x z p * conj (evaluation μ V x z q)) ∂μ

namespace Observable
variable (h : Observable V) (g : Observable D) (x : ℝ)
include h g

theorem two_points :
    ⇑(pairSource μ V D x) =ᵐ[(volume : Measure UnitTorus)] fun p =>
      ∫ q, twoForce μ V D x q (q-p) := by
  let a := g.mixed h μ x (w := fun _ => 1) measurable_const (B := 1) (fun _ => le_of_eq abs_one)
  let b := h.mixed g μ x (w := fun _ => 1) measurable_const (B := 1) (fun _ => le_of_eq abs_one)
  simpa only [pairSource,crossed,twoForce,Complex.ofReal_one,one_smul,one_mul] using
    (a.add b).averaged

theorem three_points :
    ⇑(cubicSource μ V D x) =ᵐ[(volume : Measure UnitTorus)] fun p =>
      ∫ q, threeForce μ V D x q (q-p) := by
  obtain ⟨B,hB⟩ := h.center_bound μ
  obtain ⟨C,hC⟩ := g.center_bound μ
  let a := g.mixed h μ x (h.center_meas μ) hB
  let b := h.mixed g μ x (h.center_meas μ) hB
  let c := h.mixed h μ x (g.center_meas μ) hC
  simpa only [cubicSource,crossed,threeForce,auto,smul_add,mul_add] using
    ((a.add b).add c).averaged

theorem three_int (p : UnitTorus) :
    Integrable (fun q => threeForce μ V D x q (q-p)) volume := by
  obtain ⟨B,hB⟩ := h.center_bound μ
  obtain ⟨C,hC⟩ := g.center_bound μ
  let a := g.mixed h μ x (h.center_meas μ) hB
  let b := h.mixed g μ x (h.center_meas μ) hB
  let c := h.mixed h μ x (g.center_meas μ) hC
  simpa only [threeForce,mul_add] using ((a.add b).add c).avg_int p

end Observable
end Critical.Shield.Alarm.Mass
