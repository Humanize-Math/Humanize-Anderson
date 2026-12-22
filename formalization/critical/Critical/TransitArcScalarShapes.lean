import Critical.TransitArcScalarLinks

noncomputable section
namespace Critical.LinearFlow.Meter.Trace
open Set MeasureTheory Filter Topology PAM4D FixedMass Shield.Alarm.Mass
open scoped FixedMass
local instance arcScalarDiagramOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 480000
local notation "I" => Grid 4
variable {s t x y h A B : ℝ} {a L : Coordinates.Kinetic}


def kernelSum (t : ℝ) (k : I) :=
  2*cutoffGreenSymbol t 1 + 4*cutoffGreenSymbol t (massiveFrequency 1 k)

/-- The kinetic insertion on the two external legs and four internal lines.
Here the constant-mode heat integral in the insertion is replaced by t. -/
def insertedSum (t : ℝ) (L : Coordinates.Kinetic) (k : I) :=
  let K := cutoffGreenSymbol t (massiveFrequency 1 k)
  (-(2*metricSymbol L k*K*(2*t+4*K)+4*metricSymbol L k*K^2))

def weightedSix (t : ℝ) (k : I) :=
  2*(2*t*freeHeatSymbol t (massiveFrequency 1 k))*kernelSum t k

def insertedSix (L : Coordinates.Kinetic) (t : ℝ) (k : I) :=
  2*(2*t*freeHeatSymbol t (massiveFrequency 1 k))*insertedSum t L k

theorem weighted_series (ht : 0 < t) :
    HasSum (weightedSix t) ((∑' k, wire none t k) + 8*continuum) := by
  have hh := ((wire_block none ht ht).has (Set.mem_Icc.mpr ⟨le_rfl,le_rfl⟩)).hasSum
  refine (hh.add (hasSum_ite_eq (0:I) (8*continuum))).congr_fun ?_
  intro k
  rw [wire_none ht,weightedSix,kernelSum]
  split <;> ring

theorem inserted_series (L : Coordinates.Kinetic) (ht : 0 < t) (hu : t ≤ 1/12) :
    HasSum (insertedSix L t) ((∑' k, fixedTerm L t k) - 3*trMark L*continuum) := by
  have hh := (fixedTerm_rate L ht hu).1.hasSum
  refine (hh.sub (hasSum_ite_eq (0:I) (3*trMark L*continuum))).congr_fun ?_
  intro k
  simp only [fixedTerm,insertedSix,insertedSum,oneLink,twoLinks,add_sub_cancel_right]
  ring

end Critical.LinearFlow.Meter.Trace
