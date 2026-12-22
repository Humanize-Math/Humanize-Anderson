import Critical.AlarmStopSamples

/-! On every branch use the clipping and stopping rule of the physical shooting experiment. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance alarmStopPathInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

structure StoppedPathTests (B J : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup)
    (mesh : q.RadialChoice d B s) (align : ℕ → Record.Box → Record.Box → ℝ)
    (r : Contact.Rates) (k : ℕ) {b : MassBox φ} (f : ∀ i, Option (Launch W i b)) : Prop where
  massRate : 0 < q.massRate
  power : 0 < q.η
  upper : q.η < 1
  flow : q.Continues φ W u s m B J (r.height φ d.s.β J) k f
  last : q.LastRecord d u
  single : q.SinglePath u
  short : q.SpatialTests φ W u d B s m mesh
  tests : ∃ σ : ℝ, 0 < σ ∧ ∀ R : ℝ, 0 < R →
      let scope := Method.Half.Domain W φ m q.L B J (4*b.B)
      q.EndReadings φ W B s m u R b.B ∧
      q.OffSteps φ W d B s m mesh align u scope R ∧
      q.OffPairs φ W d B s m mesh align u scope R σ
  backward : ∃ C : ℝ, 0 < C ∧
    q.Backward φ W u s m (q.trackDirections φ W d B s m mesh align) B C r

variable {φ W u q d s m mesh align} {k : ℕ} {b : MassBox φ} {f : ∀ i, Option (Launch W i b)}
  {J : ℝ} {e : Method.TailRange}

theorem StoppedPathTests.off (h : q.StoppedPathTests φ W u d B J s m mesh align r k f)
    (hd : d.s.β ≤ 10*s.δ)
    (hT : TalentiSharpSobolev4) (hB : FixedRange φ W d q.L B) (g : Alarm.Family m)
    (hk : 1 ≤ K) (hk' : 8*(10*s.setup.δ)*K < 1/100) (hm : 1 < (d.s.β/6)^(1/4:ℝ)*K)
    (hL : 0 < q.L) (hr : 0 < q.rate) (hs : 20*q.rate ≤ 1) (hh : 103 < m.H)
    (ha : m.ReadyBasis φ (q.L+1) B) (hc : Alarm.OffBall.Clipping W φ (|m.badRate|+12) B)
    (hf : MeasuredFamily W φ m u B J (r.height φ d.s.β J) b f)
    (hhalf : Method.PeelControl W φ s.half m.half q.L B J r e)
    (hseed : SeedRange φ (Seed.copy W 0) (d.s.β/2) q.L B) (hJ : Method.Half.threshold φ q.L B b.B < J)
    (hA' : 4*b.B ≤ r.height φ (d.s.β/2) J)
    (hA : 6*b.B ≤ r.height φ d.s.β J) (hb : 2*d.s.β ≤ 1) (ht : 30/d.s.β ≤ scale k)
    (hv : Method.Vary.Control W φ m 2 B J b.B (r.height φ d.s.β J) k) :
    q.SurveyTests φ W d B s m mesh align u := by
  have hs₀ := h.flow.shooting hf hA hb ht hv
  obtain ⟨σ,hσ,hh'⟩ := h.tests
  refine ⟨hL,hr,hs,h.massRate,h.power,h.upper,⟨b,hs₀.mono fun _ h _ => h⟩,
    h.last,ha,hh,h.single,h.short,σ,hσ,?_⟩
  intro R hR
  obtain ⟨hcaps,ht,hu⟩ := hh' R hR
  have hp := Method.Half.range hhalf hseed hd hA'
  exact ⟨_,hcaps.sampled hL hR b.pos.1 hJ hd hs₀ hB.seeds hseed h.single,
    hp.bounds (by linarith only [hL]) hB.positive g (by positivity) hc hT hh hk hk' hm,
    ht,hu⟩

variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem StoppedPathTests.resolve (h : q.StoppedPathTests φ W u d B J s m mesh align r k f)
    (hT : TalentiSharpSobolev4) (hp : 63 ≤ d.power) (hs : ρ ≤ q.rate)
    (hB : FixedRange φ W d q.L B) (h₀ : m.ReadyBasis φ (2+1) B)
    (hd : d.s.β ≤ 10*s.δ) (hk : 1 ≤ K) (hk' : 8*(10*s.setup.δ)*K < 1/100)
    (hx : Method.PeelControl W φ s m 2 B (Outer.threshold φ + 1) r a)
    (hz : Method.PeelControl W φ s m q.L B (Outer.threshold φ + 1) r z)
    (g : Alarm.Family m) (hm' : 1 < (d.s.β/6)^(1/4:ℝ)*K)
    (hm : Method.PrefixMode W φ s m 2 B (Outer.threshold φ + 1) K r)
    (hn : Method.PrefixMode W φ s m q.L B (Outer.threshold φ + 1) K r)
    (hL : 0 < q.L) (hr : 0 < q.rate) (hu : 20*q.rate ≤ 1) (hh : 103 < m.H)
    (ha : m.ReadyBasis φ (q.L+1) B) (hc : Alarm.OffBall.Clipping W φ (|m.badRate|+12) B)
    (hf : MeasuredFamily W φ m u B J (r.height φ d.s.β J) b f)
    (hhalf : Method.PeelControl W φ s.half m.half q.L B J r e)
    (hseed : SeedRange φ (Seed.copy W 0) (d.s.β/2) q.L B) (hJ : Method.Half.threshold φ q.L B b.B < J)
    (hA' : 4*b.B ≤ r.height φ (d.s.β/2) J)
    (hA : 6*b.B ≤ r.height φ d.s.β J) (hb : 2*d.s.β ≤ 1) (ht : 30/d.s.β ≤ scale k)
    (hv : Method.Vary.Control W φ m 2 B J b.B (r.height φ d.s.β J) k) :
    ∃ v : q.guarded.FixedObservations φ W u ρ, v.d.s.β = d.s.β := by
  obtain ⟨C,hC,hb'⟩ := h.backward
  have hw := h.off hd hT hB g hk hk' hm' hL hr hu hh ha hc hf hhalf hseed hJ hA' hA hb ht hv
  exact hw.guarded.fixed hT hp hs hB h₀ hC hd hk hk' hx hz hm hn hb'.returns

end Critical.Trajectory.Chart


