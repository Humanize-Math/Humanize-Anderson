import Critical.StayPath

/-! Restriction of an insertion layer to the graph of a measurable
choice of the auxiliary coordinate. The kinetic part and all kernels
are unchanged. -/
noncomputable section
namespace Critical.Trajectory.FirstContact
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {ρ : X → Y} (h : Measurable ρ) {n : ℕ}

def restrictSample (b : Modes.Sample Y) : Modes.Sample X where
  ref := b.ref
  V := b.V ∘ ρ
  meas u := (b.meas u).comp h
  symm x := b.symm (ρ x)

def restrictLayer (l : CutLayer Y n) : CutLayer X n where
  start := restrictSample h l.start
  M := l.M
  t := l.t
  σ := l.σ
  amplitude := l.amplitude
  time := l.time
  pos := l.pos
  χ := l.χ
  measurable := l.measurable
  range := l.range
  K x := l.K x ∘ ρ
  mask x y := l.mask x (ρ y)
  empty y := l.empty (ρ y)
  meas x u := (l.meas x u).comp h

theorem restrict_start (l : CutLayer Y n) (x : X) :
    (restrictLayer h l).start.A x = l.start.A (ρ x) := rfl

theorem restrict_sample (l : CutLayer Y n) (z : Cells.Mask n) (x : X) :
    ((restrictLayer h l).sample z).A x = (l.sample z).A (ρ x) := rfl

end Critical.Trajectory.FirstContact
