import Critical.AlarmWideSamples
import Critical.PathRuns

/-! The physical local estimates and safety margins suffice over the
entire range of mesh lengths. The course at each mass uses the same
painted experiment as the corresponding observation. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology OffBall.Source
open scoped FixedMass NNReal InnerProductSpace
local instance alarmWideMotionInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β N K B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {rates : Contact.Rates} {e : TailRange}
  {a : Course (Space Ω) m} {H M : ℝ}
open Alarm.Mass Alarm.Mass.Force Set OffBall.Source.Scan

def WidePeel (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J A : ℝ)
    (rates : Contact.Rates) (e : TailRange) : Prop :=
  ∀ K > 0, ∀ᶠ N in atTop, ∀ a : Course (Space Ω) m, a.i.length = N →
    WideDomain W φ m L B J A a →
    ∀ j < a.r.k, priorSafe a P j → ∀ t ∈ a.r.arc j,
      LowOrders a P j t (coupling a.i.strength a.i.ε) rates ∧ PeelPoints a P j t e.f e.z K e.c

theorem WidePeel.range {A : ℝ} (h : WidePeel W φ m L B J A rates e) :
    SurveyRange W φ m L B J (WideDomain W φ m L B J A) rates e :=
  ⟨fun _ ha => ha.1,h⟩

end Critical.Shield.Method

namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance alarmWidePathInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

structure SurveyPathTests (B J : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup)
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
    ∃ (A J' : ℝ) (e : Method.TailRange), b.M ≤ J' ∧
      let scope := Method.WideDomain W φ m q.L B J' A
      q.Caps φ W B s m u R J' A ∧ Method.WidePeel W φ m q.L B J' A r e ∧
      q.OffSteps φ W d B s m mesh align u scope R ∧
      q.OffPairs φ W d B s m mesh align u scope R σ
  backward : ∃ C : ℝ, 0 < C ∧
    q.Backward φ W u s m (q.trackDirections φ W d B s m mesh align) B C r

variable {φ W u q d s m mesh align} {k : ℕ} {b : MassBox φ} {f : ∀ i, Option (Launch W i b)}
  {J : ℝ}

theorem SurveyPathTests.off (h : q.SurveyPathTests φ W u d B J s m mesh align r k f)
    (hT : TalentiSharpSobolev4) (hB : FixedRange φ W d q.L B) (g : Alarm.Family m)
    (hk : 1 ≤ K) (hk' : 8*(10*s.setup.δ)*K < 1/100) (hm : 1 < (d.s.β/6)^(1/4:ℝ)*K)
    (hL : 0 < q.L) (hr : 0 < q.rate) (hs : 20*q.rate ≤ 1) (hh : 103 < m.H)
    (ha : m.ReadyBasis φ (q.L+1) B) (hc : Alarm.OffBall.Clipping W φ (|m.badRate|+12) B)
    (hf : MeasuredFamily W φ m u B J (r.height φ d.s.β J) b f)
    (hA : 6*b.B ≤ r.height φ d.s.β J) (hb : 2*d.s.β ≤ 1) (ht : 30/d.s.β ≤ scale k)
    (hv : Method.Vary.Control W φ m 2 B J b.B (r.height φ d.s.β J) k) :
    q.SurveyTests φ W d B s m mesh align u := by
  have hs₀ := h.flow.shooting hf hA hb ht hv
  obtain ⟨σ,hσ,hh'⟩ := h.tests
  refine ⟨hL,hr,hs,h.massRate,h.power,h.upper,⟨b,hs₀.mono fun _ h _ => h⟩,
    h.last,ha,hh,h.single,h.short,σ,hσ,?_⟩
  intro R hR
  obtain ⟨A,J',e,hJ,hcaps,hp,ht,hu⟩ := hh' R hR
  exact ⟨_,hcaps.sampled hR hJ hs₀ hB.seeds h.single,
    hp.range.bounds (by linarith only [hL]) hB.positive g (by positivity) hc hT hh hk hk' hm,
    ht,hu⟩

variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem SurveyPathTests.resolve (h : q.SurveyPathTests φ W u d B J s m mesh align r k f)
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
    (hA : 6*b.B ≤ r.height φ d.s.β J) (hb : 2*d.s.β ≤ 1) (ht : 30/d.s.β ≤ scale k)
    (hv : Method.Vary.Control W φ m 2 B J b.B (r.height φ d.s.β J) k) :
    ∃ v : q.guarded.FixedObservations φ W u ρ, v.d.s.β = d.s.β := by
  obtain ⟨C,hC,hb'⟩ := h.backward
  have hw := h.off hT hB g hk hk' hm' hL hr hu hh ha hc hf hA hb ht hv
  exact hw.guarded.fixed hT hp hs hB h₀ hC hd hk hk' hx hz hm hn hb'.returns

end Critical.Trajectory.Chart


