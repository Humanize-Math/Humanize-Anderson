import Critical.ShortExperiment
import Critical.ShortGridTimes

/-! Partial steps for the same trajectory, at any interior radius.
The same initial mass, noise and kinetic matrix are retained in the
endpoint equation. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory ShortTest
open scoped FixedMass NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {c B L : ℝ} (d : LocalPlan c) (q : Plan d.s.β) (m : Method q.setup)
  {j : ℕ} (p : Record.Point (scale j) L)
  (h : Available W φ d q m p B) (hv : RecordValid d q p)
  (ha : RecordBound W φ d q m p B)
  (r : Mesh q.setup (scale j) (micro (L+1) B p.i))
  (hp : Record.Parameters φ (Seed.copy W 0) p d.s.β d.s.β)


open RealAxis.HeatSymbol

def shortObservation {w : ℝ} (hw : 0 < w) {k : ℕ} (hk : r.Holds w k) :
    ShortAt (experiment W φ d q m p h hv ha r hp) w where
  m := k
  stop := hk.1.le
  principal := matrixKinetic_eq_heat (matrixCube_of_upper p.symm p.cube)
  run ω := by
    let gn := h.layers.1.good.2.1.1
    let z := m.earlier_tests W φ ha (h.aux hv) h.range.grid.fits gn r
    let y := Seed.sample φ (Seed.copy W 0) B p.i p.c p.kinetic
    let l := (m.rule W r (Readout.reference p) ⌊p.i.length⌋₊).flow r gn y
    refine ⟨l.run y ω (principal_of_valid d q p hv)
      (h.layers.1.clipped (point_mass p.size.length p.mass) p.kinetic ω)
      h.layers.1.good (z.boxes ω),rfl,?_⟩
    let t := layerTime (l.layer y) (micro (L+1) B p.i)
    change (t k ≤ time (-Real.log w) ∧ time (-Real.log w) ≤ (1+10*q.δ/2)*t k) ∧
      (t r.k ≤ time (d.s.β*scale j) ∧ time (d.s.β*scale j) ≤ (1+10*q.δ/2)*t r.k)
    have he : time (d.s.β*scale j) = r.t r.k := by
      rw [time,r.stop,sq,← Real.exp_add]
      congr 1
      ring
    unfold t
    rw [l.time y k,l.time y r.k,he,show time (-Real.log w) = w^2 by
      rw [time,neg_neg,Real.exp_log hw]]
    exact ⟨⟨hk.2.1,hk.2.2.le.trans (r.drift k hk.1).2⟩,le_rfl,
      le_mul_of_one_le_left (r.pos _).le (by linarith only [q.pos])⟩

end Critical.Shield.Method
