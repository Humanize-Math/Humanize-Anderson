import Critical.BornLayer
import Critical.BornSum
import Critical.ContactArcInitial
import Critical.JointRates

/-! The squared error from all the active insertions before the frozen
observation. The estimates use the same test state at every layer. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance bornRecordFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance bornRecordTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 410000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N K B L : ℝ} (q : Plan β) (m : Method q.setup)
  (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
  (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)

open Alarm


open Alarm.Mass

variable (ht : Fits q.setup N ⌊p.i.length⌋₊ m.width.B) (hp : Principal p.kinetic)
  (hd : β ≤ 10*q.δ)

open Outer TwoLoop.Return
variable (u : SectionAt r)
local notation "π₀" => (Seed.product P : Measure (ℕ → Ω))


def layerCost (t : ℝ) :=
  (t*(2*(q.setup.potential/micro (L+1) B p.i)))^2*81*Real.sqrt (Real.exp (-β*N))

def appliedLayer (j : ℕ) (z : ℕ → Ω) : UnitTorusL2 :=
  let y := m.physicalContact W φ q p r h u ht hp hd
  let T := m.increase W φ p.i r B p.c p.kinetic (Readout.reference p) h.good.2.1.1 j
  ((y.S:ℂ) • T z) (Born.trial (y.a.shortGreen y.s) (freeNoise φ (Seed.copy W 0) p.i p.g z) oneMode)

include ht hp in
theorem reached_uniform {j : ℕ} (hj : j ≤ r.k) (z : ℕ → Ω) :
    ‖(m.reached W φ q p r h j).start.V z‖ ≤ q.setup.potential/micro (L+1) B p.i :=
  Alarm.physical_bound W φ m (matrixCube_of_upper p.symm p.cube)
    h.good.2.1.1 r ht h hp (point_mass p.size.length p.mass) 0 (restore W z) j hj

theorem layer_test {j : ℕ} (hj : j < u.k)
    (hi : p.i.ε * φ.radius < 1 / 2)
    (ha : amplitudeSq p.i (RealAxis.HeatSymbol.time u.s) p.g ≤ 1)
    (he : ∀ l, (supply P).real (m.active W φ p.i r B p.c p.kinetic
      (Readout.reference p) h.good.2.1.1 j l) ≤ Real.exp (-β*N)) :
    Measurable (m.appliedLayer W φ q p r h ht hp hd u j) ∧
    Stay.Second π₀ (m.appliedLayer W φ q p r h ht hp hd u j)
      ((2+6*energyPrice φ)*layerCost (B := B) q p (RealAxis.HeatSymbol.time u.s)) := by
  let y := m.physicalContact W φ q p r h u ht hp hd
  have hj' := hj.trans_le u.stop
  have hb (z) : ‖m.increase W φ p.i r B p.c p.kinetic (Readout.reference p) h.good.2.1.1 j z‖ ≤
      2*(q.setup.potential/micro (L+1) B p.i) := by
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (m.reached_uniform W φ q p r h ht hp hj' z)
      (m.reached_uniform W φ q p r h ht hp hj'.le z))
  have hs := m.increase_cost W φ p.i r B p.c p.kinetic (Readout.reference p)
    h.good.2.1.1 j hj' (Real.exp_pos _).le y.positive he hb
  exact priced_test φ (Seed.copy W 0) p.i y p.g (matrixCube_of_upper p.symm p.cube) rfl hi ha hs

end Critical.Shield.Method
