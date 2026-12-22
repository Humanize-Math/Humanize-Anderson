import Critical.ContactFirstArc
import Critical.ContactArcFlow
import Critical.AlarmOrigin

/-! Continuity and first contact for the restored noise on the
physical mesh, including the final post-insertion value. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 410000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N K B L : ℝ} (q : Plan β) (m : Method q.setup)
  (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
  (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)

open Alarm


variable (ht : Fits q.setup N ⌊p.i.length⌋₊ m.width.B) (hp : Principal p.kinetic)
  (hd : β ≤ 10*q.δ)

def track (j : ℕ) : ℝ → ℝ :=
  arcMean (Readout.reference p) (m.reached W φ q p r h j).start (Seed.product P)

theorem track_value {j : ℕ} (hj : j ≤ r.k) {x : ℝ} (hx : x ∈ r.arc j) :
    m.track W φ q p r h j x =
    ((m.physicalContact W φ q p r h (r.onArc hj hx) ht hp hd).mean (Seed.product P) 0 0).re := by
  let y := m.physicalContact W φ q p r h (r.onArc hj hx) ht hp hd
  rw [← y.arc_scalar (Seed.product P),show -y.s = x from neg_neg x]
  rfl

include ht hp hd in
theorem track_continuous (j : ℕ) (hj : j ≤ r.k) :
    ContinuousOn (m.track W φ q p r h j) (r.arc j) := by
  have hh : 0 < micro (L+1) B p.i := (r.pos 0).trans_eq r.start
  apply continuous_arcMean (δ := β) _ _ _ (div_nonneg q.setup.bound hh.le)
    (t := Real.exp (-2*β*N))
  · intro z
    exact Alarm.physical_bound W φ m (matrixCube_of_upper p.symm p.cube)
      h.good.2.1.1 r ht h hp (point_mass p.size.length p.mass) 0 (restore W z) j hj
  · intro x hx
    have hu := (r.onArc hj hx).short
    change RealAxis.HeatSymbol.time (-x) ≤ _ at hu
    rwa [RealAxis.HeatSymbol.time,neg_neg] at hu
  · intro x hx
    exact ⟨m.physicalContact W φ q p r h (r.onArc hj hx) ht hp hd,rfl,rfl,neg_neg _⟩

end Critical.Shield.Method
