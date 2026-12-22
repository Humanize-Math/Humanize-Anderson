import Critical.PathMotion

/-! Combining the two positive-limit estimates and the physical
path data. The chart may depend on the complete sequence of launches. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
variable {φ W u q d s m mesh align}


open Method.Vary Method.MeanPath
variable {k : ℕ} {b : MassBox φ} {f : ∀ i, Option (Launch W i b)}
  {J : ℝ} [StandardBorelSpace Ω] [Nonempty Ω]

theorem PathTests.resolve (h : q.PathTests φ W u d B J s m mesh align r k f)
    (hT : TalentiSharpSobolev4) (hp : 63 ≤ d.power) (hs : ρ ≤ q.rate)
    (hB : FixedRange φ W d q.L B) (h₀ : m.ReadyBasis φ (2+1) B)
    (hd : d.s.β ≤ 10*s.δ) (hk : 1 ≤ K) (hk' : 8*(10*s.setup.δ)*K < 1/100)
    (hx : Method.PeelControl W φ s m 2 B (Outer.threshold φ + 1) r a)
    (hz : Method.PeelControl W φ s m q.L B (Outer.threshold φ + 1) r z)
    (hm : Method.PrefixMode W φ s m 2 B (Outer.threshold φ + 1) K r)
    (hn : Method.PrefixMode W φ s m q.L B (Outer.threshold φ + 1) K r)
    (hL : 0 < q.L) (hr : 0 < q.rate) (hu : 20*q.rate ≤ 1) (hh : 103 < m.H)
    (ha : m.ReadyBasis φ (q.L+1) B) (hc : Alarm.OffBall.Clipping W φ (|m.badRate|+12) B)
    (hf : MeasuredFamily W φ m u B J (r.height φ d.s.β J) b f)
    (hA : 6*b.B ≤ r.height φ d.s.β J) (hb : 2*d.s.β ≤ 1) (ht : 30/d.s.β ≤ scale k)
    (hv : Method.Vary.Control W φ m 2 B J b.B (r.height φ d.s.β J) k) :
    ∃ v : q.guarded.FixedObservations φ W u ρ, v.d.s.β = d.s.β := by
  obtain ⟨C,hC,hb'⟩ := h.backward
  have hw := h.off hL hr hu hh ha hc hf hA hb ht hv
  exact hw.guarded.fixed hT hp hs hB h₀ hC hd hk hk' hx hz hm hn hb'.returns

end Critical.Trajectory.Chart
