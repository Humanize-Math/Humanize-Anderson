import PaperAlignment.FiniteFourierHeat

/-! Product windows for the low-time and high-time finite parts. -/
noncomputable section
namespace Critical.TwoLoop.Return.FinitePart
open Filter MeasureTheory Set PAM4D FixedMass
open scoped Topology
set_option maxHeartbeats 420000
local notation "X" => Coordinates 4
variable (m : UnitTorusMollifier) (p : X) {t : ℝ}

local notation "P" => ℝ × X

def lo (m : UnitTorusMollifier) (z : P) := z.1 * density m z.2
def hi (m : UnitTorusMollifier) (z : P) := z.1 * (1 - density m z.2)
def rad (z : P) := z.1 * squareSum z.2
def loMeasure (T : ℝ) : Measure P := (volume.restrict (Ioc 0 T)).prod volume
def hiMeasure (T : ℝ) : Measure P := (volume.restrict (Ioi T)).prod volume

theorem lo_measurable : Measurable (lo m) :=
  measurable_fst.mul ((density_measurable m).comp measurable_snd)
theorem hi_measurable : Measurable (hi m) :=
  measurable_fst.mul (measurable_const.sub ((density_measurable m).comp measurable_snd))
theorem rad_measurable : Measurable rad := by
  unfold rad squareSum
  fun_prop

end Critical.TwoLoop.Return.FinitePart
end

