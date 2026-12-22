import Critical.ShortProbeChart
import Critical.AlarmHalfMotion

/-! The half-clock path tests need only the remaining exterior and
cumulant estimates. The interior moment tests follow from the same
survey used by the rest of the trajectory. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance shortProbePathInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

structure CorePathTests (B J : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup)
    (mesh : q.RadialChoice d B s) (align : ℕ → Record.Box → Record.Box → ℝ)
    (r : Contact.Rates) (k : ℕ) {b : MassBox φ} (f : ∀ i, Option (Launch W i b)) : Prop where
  massRate : 0 < q.massRate
  power : 0 < q.η
  upper : q.η < 1
  flow : q.Continues φ W u s m B J (r.height φ d.s.β J) k f
  last : q.LastRecord d u
  single : q.SinglePath u
  short : q.CoreSpatial φ W u d B s m mesh
  tests : ∃ σ : ℝ, 0 < σ ∧ ∀ R : ℝ, 0 < R →
    ∃ A : ℝ, A ≤ r.height φ (d.s.β/2) J ∧
      let scope := Method.Half.Domain W φ m q.L B J A
      q.Caps φ W B s m u R J A ∧
      q.OffSteps φ W d B s m mesh align u scope R ∧
      q.OffPairs φ W d B s m mesh align u scope R σ
  backward : ∃ C : ℝ, 0 < C ∧
    q.Backward φ W u s m (q.trackDirections φ W d B s m mesh align) B C r

variable {φ W u q d s m mesh align} {k : ℕ} {b : MassBox φ} {f : ∀ i, Option (Launch W i b)}
  {J : ℝ} {e : Method.TailRange}

theorem CorePathTests.half (h : q.CorePathTests φ W u d B J s m mesh align r k f)
    (hd : d.s.β ≤ 10*s.δ)
    (hT : TalentiSharpSobolev4) (hB : FixedRange φ W d q.L B) (g : Alarm.Family m)
    (hk : 1 ≤ K) (hk' : 8*(10*s.setup.δ)*K < 1/100) (hm : 1 < (d.s.β/6)^(1/4:ℝ)*K)
    (hL : 0 < q.L) (hh : 103 < m.H)
    (hc : Alarm.OffBall.Clipping W φ (|m.badRate|+12) B)
    (hf : MeasuredFamily W φ m u B J (r.height φ d.s.β J) b f)
    (hhalf : Method.PeelControl W φ s.half m.half q.L B J r e)
    (hseed : SeedRange φ (Seed.copy W 0) (d.s.β/2) q.L B) (hJ : b.M ≤ J)
    (hA : 6*b.B ≤ r.height φ d.s.β J) (hb : 2*d.s.β ≤ 1) (ht : 30/d.s.β ≤ scale k)
    (hv : Method.Vary.Control W φ m 2 B J b.B (r.height φ d.s.β J) k) :
    q.HalfPathTests φ W u d B J s m mesh align r k f := by
  refine ⟨h.massRate,h.power,h.upper,h.flow,h.last,h.single,?_,h.tests,h.backward⟩
  apply h.short.spatial (J := J) hd
  intro R hR
  have hs₀ := h.flow.shooting hf hA hb ht hv
  obtain ⟨_,_,hh'⟩ := h.tests
  obtain ⟨A,hA',hcaps,_,_⟩ := hh' R hR
  have hp := Method.Half.range hhalf hseed hd hA'
  exact ⟨A,|m.badRate|+12,r,e,hcaps.half hL hR hJ hs₀ hB.seeds h.single,hp,
    hp.bounds (by linarith only [hL]) hB.positive g (by positivity) hc hT hh hk hk' hm⟩

variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem CorePathTests.resolve (h : q.CorePathTests φ W u d B J s m mesh align r k f)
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
    (hseed : SeedRange φ (Seed.copy W 0) (d.s.β/2) q.L B) (hJ : b.M ≤ J)
    (hA : 6*b.B ≤ r.height φ d.s.β J) (hb : 2*d.s.β ≤ 1) (ht : 30/d.s.β ≤ scale k)
    (hv : Method.Vary.Control W φ m 2 B J b.B (r.height φ d.s.β J) k) :
    ∃ v : q.guarded.FixedObservations φ W u ρ, v.d.s.β = d.s.β := by
  have h' := h.half hd hT hB g hk hk' hm' hL hh hc hf hhalf hseed hJ hA hb ht hv
  exact h'.resolve hT hp hs hB h₀ hd hk hk' hx hz g hm' hm hn hL hr hu hh ha hc hf hhalf
    hseed hJ hA hb ht hv

end Critical.Trajectory.Chart
