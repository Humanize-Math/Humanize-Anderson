import Critical.PhysicalStay
import Critical.RecordedEnd
import Critical.RecordedReadout
import Critical.Aligned

/-! The first-contact condition is stated on real vectors, including
the original physical endpoint. The auxiliary probe law is constructed. -/
noncomputable section
open PAM4D FixedMass MeasureTheory Filter Topology
open scoped ENNReal FixedMass
namespace Critical.Trajectory
open Paths
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
variable {K : Type*} [TopologicalSpace K] [CompactSpace K] {d : Model K}
    {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {φ : UnitTorusMollifier} {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
    {u : ℝ}

/-- Data before terminal selection, law comparison and extraction. -/
structure Inputs (d : Model K) (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (u : ℝ) where
  control : Control d φ W u
  pairs : Aligned φ W d u
  tests : PhysicalStays d φ W u
  cubic : ShortTest.ScreenedExperiments lawHomeo (scheme d φ W u) (d.rate/2) φ W
  damped : Readout.RecordedMeasurements lawHomeo (scheme d φ W u) (d.rate/2) φ W

def Inputs.construction (h : Inputs d φ W u) :
    Construction φ W lawHomeo (scheme d φ W u) u MatrixProbe.law (Ω × ℝ) where
  cutoff := rfl
  width := rfl
  law _ _ := lawHomeo.apply_symm_apply _
  metric := ScaledLP.BL
  approximation := h.control.approximation
  compare := (scheme d φ W u).comparison_of_lifts h.pairs.lifts
  probes := h.tests.stays.control h.control
  rate := d.rate/2
  positive := half_pos h.control.rate
  error := ⟨1,zero_le_one,Eventually.of_forall fun _ => le_of_eq (one_mul _).symm⟩
  trials := h.cubic.recorded.experiments.trials
  nodes := h.damped.toNodes

end Critical.Trajectory
