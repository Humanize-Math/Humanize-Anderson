import Critical.TransitArcScalarSlab

noncomputable section
namespace Critical.LinearFlow.Meter.Trace
open Set MeasureTheory Filter Topology PAM4D FixedMass Shield.Alarm.Mass
open scoped FixedMass
local instance scalarWickOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 480000
local notation "I" => Grid 4
variable {s t x y h A B : ℝ} {a L : Coordinates.Kinetic}


def stem (t p m A B u : ℝ) :=
  -(2*t*m/p)*((A*u+B)*t+A/p)*Real.exp (-(u*t)*p)

theorem stem_deriv (t m A B u : ℝ) {p : ℝ} (hp : 0 < p) :
    HasDerivAt (stem t p m A B) ((A*u+B)*(2*t^3*m*Real.exp (-(u*t)*p))) u := by
  have ha := ((((hasDerivAt_id' u).const_mul A).add_const B).mul_const t).add_const (A/p)
  have he := ((((hasDerivAt_id' u).mul_const t).neg).mul_const p).exp
  refine ((ha.const_mul (-(2*t*m/p))).mul he).congr_deriv ?_
  field_simp
  ring

theorem slab_eq (L : Coordinates.Kinetic) (t A B : ℝ) (hxy : x ≤ y) (k : I) :
    slab L t A B x y k =
      stem t (massiveFrequency 1 k) (metricSymbol L k) A B y -
        stem t (massiveFrequency 1 k) (metricSymbol L k) A B x := by
  rw [slab,← intervalIntegral.integral_of_le hxy]
  have hc : Continuous (fun u => weighted L t A B u k) := by
    unfold weighted insertion freeHeatSymbol
    fun_prop
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => stem_deriv t (metricSymbol L k) A B u (massiveFrequency_pos zero_lt_one k))
    (hc.intervalIntegrable _ _)

def oneLink (L : Coordinates.Kinetic) (t : ℝ) (k : I) :=
  2*t*freeHeatSymbol t (massiveFrequency 1 k)*metricSymbol L k*
    cutoffGreenSymbol t (massiveFrequency 1 k)*t

def twoLinks (L : Coordinates.Kinetic) (t : ℝ) (k : I) :=
  2*t*freeHeatSymbol t (massiveFrequency 1 k)*metricSymbol L k*
    (cutoffGreenSymbol t (massiveFrequency 1 k))^2

private theorem exp_two (t p : ℝ) :
    Real.exp (-(2*t)*p) = Real.exp (-(1*t)*p)^2 := by
  rw [show -(2*t)*p = -(1*t)*p + -(1*t)*p by ring,Real.exp_add,sq]

private theorem exp_three (t p : ℝ) :
    Real.exp (-(3*t)*p) = Real.exp (-(1*t)*p)^3 := by
  rw [show -(3*t)*p = -(2*t)*p + -(1*t)*p by ring,Real.exp_add,exp_two]
  ring

theorem oneLink_eq (L : Coordinates.Kinetic) (t : ℝ) (k : I) :
    oneLink L t k = slab L t 0 1 1 2 k := by
  rw [slab_eq L t 0 1 (by norm_num : (1:ℝ) ≤ 2)]
  unfold oneLink stem cutoffGreenSymbol freeHeatSymbol
  rw [exp_two]
  simp only [one_mul]
  ring

theorem twoLinks_eq (L : Coordinates.Kinetic) (t : ℝ) (k : I) :
    twoLinks L t k = slab L t 1 (-1) 1 2 k + slab L t (-1) 3 2 3 k := by
  rw [slab_eq L t 1 (-1) (by norm_num : (1:ℝ) ≤ 2),
    slab_eq L t (-1) 3 (by norm_num : (2:ℝ) ≤ 3)]
  unfold twoLinks stem cutoffGreenSymbol freeHeatSymbol
  rw [exp_three,exp_two]
  simp only [one_mul]
  ring

end Critical.LinearFlow.Meter.Trace
