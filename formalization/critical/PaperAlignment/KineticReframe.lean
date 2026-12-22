import Critical.ScoreTrack
import PaperAlignment.KineticRecovery
import PaperAlignment.KineticTestLimit

/-! Earlier test values in a moving observation chart. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection
open FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped ENNReal FixedMass ComplexConjugate InnerProductSpace Topology
local instance generalTimeUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000


open Critical.Form.Units

def rescaledWindow (b : Window) {r : ℝ} (hr : 0 < r) : Window :=
  { b with t := r^2*b.t, pos := mul_pos (sq_pos_of_pos hr) b.pos }

namespace Step
variable {b : Window} {δ α r : ℝ} (y : Step b δ) (hr : 0 < r)

def reframe : Step (rescaledWindow b hr) δ :=
  ⟨y.s,y.d,y.p,y.kinetic,y.before⟩

theorem reframe_ratio : (y.reframe hr).ratio = y.ratio/r^2 := by
  change y.s/(r^2*b.t) = y.s/b.t/r^2
  simp only [div_eq_mul_inv, mul_inv]
  ring

theorem reframe_heat (ha : 0 ≤ α) (f : EuclideanRealL2) :
    (y.reframe hr).heat ha f = y.heat ha (Critical.Form.Units.testing hr f) := by
  rw [heat,heat,test_change (w := b) (v := rescaledWindow b hr) hr rfl rfl]
  rfl

theorem reframe_mark (ha : 0 ≤ α) (f : EuclideanRealL2) :
    (y.reframe hr).mark ha f = y.mark ha (Critical.Form.Units.testing hr f) := by
  rw [mark,mark,reframe_heat]
  rfl

theorem reframe_cost (ha : 0 ≤ α) (f : EuclideanRealL2) :
    (y.reframe hr).cost ha f = y.cost ha (Critical.Form.Units.testing hr f) := by
  rw [cost,cost,reframe_heat]
  rfl

end Step
end Critical.Shield.Alarm.Selection
