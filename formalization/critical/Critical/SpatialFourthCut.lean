import Critical.SpatialFourthSmall

noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance spatialFourthCutFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance spatialFourthCutProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

local notation "ν" => (volume : Measure UnitTorus)
namespace Gate
open Method.MeanPath
variable {x : UnitTorus} {R w s t τ n A B C D M T : ℝ} {u : UnitTorusL2}


def region (x : UnitTorus) (R w : ℝ) := Metric.closedBall x (R+2*w)

def cut (x : UnitTorus) (R w : ℝ) (Q : C(UnitTorus,ℝ)) : C(UnitTorus,ℝ) :=
  ⟨fun y => Q y * max 0 (min 1 (2+(R-dist y x)/w)),by fun_prop⟩

theorem cut_near (Q : C(UnitTorus,ℝ)) (hw : 0 < w) {y : UnitTorus}
    (hy : dist y x ≤ R+w) : cut x R w Q y = Q y := by
  have he : 1 ≤ 2+(R-dist y x)/w := by
    have hh := (le_div_iff₀ hw).mpr (show -1*w ≤ R-dist y x by linarith)
    linarith
  change Q y * max 0 (min 1 (2+(R-dist y x)/w)) = _
  rw [min_eq_left he,max_eq_right zero_le_one,mul_one]

theorem cut_far (Q : C(UnitTorus,ℝ)) (hw : 0 < w) {y : UnitTorus}
    (hy : y ∉ region x R w) : cut x R w Q y = 0 := by
  change ¬dist y x ≤ R+2*w at hy
  have he : 2+(R-dist y x)/w ≤ 0 := by
    have hh := (div_le_iff₀ hw).mpr (show R-dist y x ≤ -2*w by linarith only [not_le.mp hy])
    linarith
  change Q y * max 0 (min 1 (2+(R-dist y x)/w)) = _
  rw [max_eq_left ((min_le_right _ _).trans he),mul_zero]

theorem cut_size (x : UnitTorus) (R w : ℝ) (Q : C(UnitTorus,ℝ)) (y : UnitTorus) :
    |cut x R w Q y| ≤ |Q y| := by
  change |Q y * max 0 (min 1 (2+(R-dist y x)/w))| ≤ _
  rw [abs_mul,abs_of_nonneg (le_max_left (0:ℝ) (min 1 (2+(R-dist y x)/w)))]
  exact mul_le_of_le_one_right (abs_nonneg _) (max_le zero_le_one (min_le_left _ _))

def occupied (x : UnitTorus) (R w : ℝ) (Q : C(UnitTorus,ℝ)) :=
  region x R w ∩ {y | Q y ≠ 0}

theorem occupied_measurable (x : UnitTorus) (R w : ℝ) (Q : C(UnitTorus,ℝ)) :
    MeasurableSet (occupied x R w Q) :=
  measurableSet_closedBall.inter (Q.continuous.measurable (measurableSet_singleton (0:ℝ))).compl

end Gate
end Critical.Shield.Spatial
