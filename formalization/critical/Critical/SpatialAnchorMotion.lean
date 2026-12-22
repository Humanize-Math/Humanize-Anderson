import Critical.SpatialAnchorChart
import Critical.AlarmBridgeResolve
import Critical.AlarmAlignMotion

/-! Recorded paths with the actual scale-pair tests and only the three
anchored integral bounds at the first heat radius. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance archiveMotionInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 720000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (u : ℝ) (q : Chart) {B K C ρ : ℝ}
  (d : LocalPlan (q.rate/2)) (s : Seed.Plan d.s.β) (m : Method s.setup)
  (mesh : q.RadialChoice d B s)
  (align : ℕ → Record.Box → Record.Box → ℝ)
  {r : Contact.Rates} {a z : Method.TailRange}



open Method.Vary Method.MeanPath

structure ArchivedPathTests (B J : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup)
    (align : ℕ → Record.Box → Record.Box → ℝ)
    (r : Contact.Rates) (b : MassBox φ) : Prop where
  massRate : 0 < q.massRate
  power : 0 < q.η
  upper : q.η < 1
  last : q.LastRecord d u
  single : q.SinglePath u
  short : q.AnchorSpatial φ W u d B s m (q.radialChoice d B s)
  tests : ∃ σ : ℝ, 0 < σ ∧ ∀ R : ℝ, 0 < R →
      let scope := Method.Half.Domain W φ m q.L B J (4*(2*b.B))
      q.OffSteps φ W d B s m (q.radialChoice d B s) align u scope R ∧
      q.OffLifts φ W d B s m (q.radialChoice d B s) scope align u R σ
  backward : ∃ C : ℝ, 0 < C ∧
    q.Backward φ W u s m (q.trackDirections φ W d B s m (q.radialChoice d B s) align) B C r

variable {φ W u q d s m align} {k : ℕ} {b : MassBox φ}
  {J : ℝ} {e : Method.TailRange}

variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem ArchivedPathTests.mounted
    (h : q.ArchivedPathTests φ W u d B J s m align r b)
    (hcont : Batch.ContinuousData q u k) (hstart : Batch.Started q W φ m B u J b.B k)
    (hprice : massPrice φ B b.B < J)
    (hw : ∀ᶠ N in atTop, ∀ z : Gauge W φ m B N, z.Works (J+1) b.B ∧
      1/Real.sqrt N ≤ d.s.β/256)
    (hl : q.L = 2) (hd : d.s.β ≤ 10*s.δ)
    (hseed : SeedRange φ (Seed.copy W 0) (d.s.β/2) q.L B)
    (hA : 4*(3*b.B) ≤ r.height φ (d.s.β/2) J)
    (hist : ∀ᶠ i in Cutoff.approach u, Nonempty ((q.plan i).History b (Seed.copy W 0) i))
    (hT : TalentiSharpSobolev4) (hB : FixedRange φ W d q.L B) (g : Alarm.Family m)
    (hk : 1 ≤ K) (hk' : 8*(10*s.setup.δ)*K < 1/100) (hm : 1 < (d.s.β/6)^(1/4:ℝ)*K)
    (hh : 103 < m.H) (hc : Alarm.OffBall.Clipping W φ (|m.badRate|+12) B)
    (hhalf : Method.PeelControl W φ s.half m.half q.L B J r e)
    (hr : 0 < q.rate) (hs : 20*q.rate ≤ 1) (ha : m.ReadyBasis φ (q.L+1) B)
    (center : Batch.Centers q φ W m B u (2*b.B) k)
    (hJ : Method.Half.threshold φ q.L B (3*b.B) < J) (hj : b.M ≤ J)
    (hδ : s.δ ≤ d.s.β) (hu : d.s.β ≤ 1/100000000)
    (hscarce : ∀ J' : ℝ, Spatial.ScarceAt W φ m 2 B J' (r.height φ d.s.β J')) :
    q.MountedPathTests φ W u d B J s m (q.radialChoice d B s) align r b := by
  obtain ⟨σ,hσ,hh'⟩ := h.tests
  have hL : 0 < q.L := by rw [hl]; norm_num
  have hp := Method.Half.range hhalf hseed hd hA
  have y : Method.Tilt.Data W φ m q.L B J (4*(3*b.B)) r e (|m.badRate|+12) :=
    ⟨hd,hseed,hA,hhalf,
      hp.bounds (by linarith only [hL]) hB.positive g (by positivity) hc hT hh hk hk' hm⟩
  have ha' : 4*(2*b.B) < 4*(3*b.B) := by linarith only [b.pos.1]
  have hw' : ∀ R : ℝ, 0 < R →
      q.OffSteps φ W d B s m (q.radialChoice d B s) align u
        (Method.Half.Domain W φ m q.L B J (4*(2*b.B))) R :=
    fun R hR => (hh' R hR).1
  have hrise := domain_rise (q := q) (W := W) (φ := φ) (m := m) (B := B) (J := J) ha'.le
  have hcontrol := travel_control hL hr hs h.massRate h.power h.upper hist h.last ha h.single
    y.bounds hB.positive (fun R hR => (hw' R hR).mono hrise)
  have exceptional (R : ℝ) (hR : 0 < R) : q.Exceptional φ W B s m align u R (2*b.B) :=
    (hw' R hR).exceptional hcontrol hist hR b.pos.1 hl hprice h.single
      hcont hstart hw
  have hj' := (Method.Half.threshold_mono hL hB.positive
    (show 2*b.B ≤ 3*b.B by linarith only [b.pos.1])).trans_lt hJ
  obtain ⟨J',hA',hJ'⟩ := ((large_height φ r s.beta (3*b.B)).and (eventually_ge_atTop J)).exists
  have hc' : Spatial.ScarceAt W φ m q.L B J' (r.height φ d.s.β J') := by
    rw [hl]
    exact hscarce J'
  refine ⟨h.massRate,h.power,h.upper,h.last,h.single,
    h.short.paired hd hc' y.bounds hJ' hA' ?_,⟨σ,hσ,?_⟩,h.backward⟩
  · intro R hR
    have caps := (exceptional R hR).caps center hw' hcontrol y hL hR
      (mul_pos (by norm_num) b.pos.1) ha' hj' hJ hj hist hB.seeds h.single
    exact caps.half hL hR hj hist hB.seeds h.single
  · intro R hR
    exact ⟨exceptional R hR,hw' R hR,
      (hh' R hR).2.pairs hR h.single g hh hB.positive hδ hu hT⟩

end Critical.Trajectory.Chart
