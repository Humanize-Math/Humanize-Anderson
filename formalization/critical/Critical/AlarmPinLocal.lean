import Critical.AlarmTiltPinMotion
import Critical.ShortLocalMotion

/-! Comparison at a nondegenerate interval requires no separate endpoint test. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance reducedPinInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (u : ℝ) (q : Chart) {B K C ρ : ℝ}
  (d : LocalPlan (q.rate/2)) (s : Seed.Plan d.s.β) (m : Method s.setup)
  (mesh : q.RadialChoice d B s)
  (align : ℕ → Record.Box → Record.Box → ℝ)
  {r : Contact.Rates} {a z : Method.TailRange}



open Method.Vary Method.MeanPath

structure PinPathTests (B J : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup)
    (mesh : q.RadialChoice d B s) (align : ℕ → Record.Box → Record.Box → ℝ)
    (r : Contact.Rates) (k : ℕ) {b : MassBox φ} (f : ∀ i, Option (Launch W i b)) : Prop where
  massRate : 0 < q.massRate
  power : 0 < q.η
  upper : q.η < 1
  flow : q.Continues φ W u s m B J (r.height φ d.s.β J) k f
  last : q.LastRecord d u
  single : q.SinglePath u
  short : q.PairedSpatial φ W u d B s m mesh
  tests : ∃ σ : ℝ, 0 < σ ∧ ∀ R : ℝ, 0 < R →
      let scope := Method.Half.Domain W φ m q.L B J (4*b.B)
      q.PinRecords φ W B s m align u R (2*b.B) ∧
      q.OffSteps φ W d B s m mesh align u scope R ∧
      q.OffPairs φ W d B s m mesh align u scope R σ
  backward : ∃ C : ℝ, 0 < C ∧
    q.Backward φ W u s m (q.trackDirections φ W d B s m mesh align) B C r

variable {φ W u q d s m mesh align} {k : ℕ} {b : MassBox φ} {f : ∀ i, Option (Launch W i b)}
  {J : ℝ} {e : Method.TailRange}

theorem PinPathTests.toCore (h : q.PinPathTests φ W u d B J s m mesh align r k f)
    (hd : d.s.β ≤ 10*s.δ) : q.CorePinPathTests φ W u d B J s m mesh align r k f :=
  ⟨h.massRate,h.power,h.upper,h.flow,h.last,h.single,h.short.core hd,h.tests,h.backward⟩

end Critical.Trajectory.Chart
