import Critical.SamplingEntry

/-! No freedom to replace a layer at the observation or terminal
radius by a layer generated with a different probability law. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open scoped FixedMass NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 610000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {c B L : ℝ} (d : LocalPlan c) (q : Plan d.s.β) (m : Method q.setup)
  {j : ℕ} (p : Record.Point (scale j) L)

def recordDefect := p.i.y*Real.sqrt p.G.det/scale j - 1
def RecordValid := matrixCube p.G ((10*q.δ)/256) ∧ |recordDefect p| ≤ 2*d.s.β/1000

def RecordBound (B : ℝ) :=
  Alarm.Numbers W φ m (L+1) B (scale j) p.i p.c (recordDefect p) (matrixCube_of_upper p.symm p.cube)

def RecordAux (B : ℝ) :=
  m.EarlierAverages W φ (L+1) B (scale j) p.i p.c (matrixCube_of_upper p.symm p.cube)

theorem principal_of_valid (hv : RecordValid d q p) : Seed.Principal p.kinetic := by
  refine recorded_principal p fun a b => (hv.1 a b).trans ?_
  linarith only [q.small]

variable (h : Seed.Ready φ (Seed.copy W 0) q L B (scale j) p.i)
  (hv : RecordValid d q p) (ha : RecordBound W φ d q m p B) (hf : RecordAux W φ d q m p B)
  (hs : Fits q.setup (scale j) ⌊p.i.length⌋₊ m.width.B)
  (r : Mesh q.setup (scale j) (micro (L+1) B p.i))

def recordedLayers : p.Layers φ (Seed.copy W 0) q.setup.C d.s.β :=
  Readout.earlyLayers d q p r (m.earlier_tests W φ ha hf hs h.1.good.2.1.1 r) h
    (principal_of_valid d q p hv) hv.2

include h hv ha hf hs in
theorem read_prefix (he : d.s.r j = Real.exp (-d.s.b*scale j)) :
    let a := recordedLayers W φ d q m p h hv ha hf hs r
    ∃ b : EarlyEntry (d.linked q) p a, b.m < r.k ∧
      r.t b.m ≤ (d.s.r j)^2 ∧ (d.s.r j)^2 ≤ (1+10*q.δ/2)*r.t b.m :=
  early_entry d q p r (m.earlier_tests W φ ha hf hs h.1.good.2.1.1 r) h
    (principal_of_valid d q p hv) hv.2 he hv.1

end Critical.Shield.Method
