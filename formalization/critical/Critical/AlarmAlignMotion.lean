import Critical.AlarmMountMotion
import Critical.AlarmAlignUniform
import Critical.AlarmAlignCurves

/-! Physical path tests on the common schedule. All cap inputs at
coincident masses follow from the observed shooting data. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance alarmAlignMotionInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

structure RecordedPathTests (B J : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup)
    (align : ℕ → Record.Box → Record.Box → ℝ)
    (r : Contact.Rates) (b : MassBox φ) : Prop where
  massRate : 0 < q.massRate
  power : 0 < q.η
  upper : q.η < 1
  last : q.LastRecord d u
  single : q.SinglePath u
  short : q.PairedSpatial φ W u d B s m (q.radialChoice d B s)
  tests : ∃ σ : ℝ, 0 < σ ∧ ∀ R : ℝ, 0 < R →
      let scope := Method.Half.Domain W φ m q.L B J (4*(2*b.B))
      q.OffSteps φ W d B s m (q.radialChoice d B s) align u scope R ∧
      q.OffPairs φ W d B s m (q.radialChoice d B s) align u scope R σ
  backward : ∃ C : ℝ, 0 < C ∧
    q.Backward φ W u s m (q.trackDirections φ W d B s m (q.radialChoice d B s) align) B C r

variable {φ W u q d s m align} {k : ℕ} {b : MassBox φ}
  {J : ℝ} {e : Method.TailRange}

theorem RecordedPathTests.mounted
    (h : q.RecordedPathTests φ W u d B J s m align r b)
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
    (hr : 0 < q.rate) (hs : 20*q.rate ≤ 1) (ha : m.ReadyBasis φ (q.L+1) B) :
    q.MountedPathTests φ W u d B J s m (q.radialChoice d B s) align r b := by
  obtain ⟨σ,hσ,hh'⟩ := h.tests
  have hL : 0 < q.L := by rw [hl]; norm_num
  have hp := Method.Half.range hhalf hseed hd hA
  have hbounds := hp.bounds (by linarith only [hL]) hB.positive g
    (show 0 ≤ |m.badRate|+12 by positivity) hc hT hh hk hk' hm
  have hrise := domain_rise (q := q) (W := W) (φ := φ) (m := m) (B := B) (J := J)
    (show 4*(2*b.B) ≤ 4*(3*b.B) by linarith only [b.pos.1])
  have hcontrol := travel_control hL hr hs h.massRate h.power h.upper hist h.last ha h.single
    hbounds hB.positive (fun R hR => (hh' R hR).1.mono hrise)
  refine ⟨h.massRate,h.power,h.upper,h.last,h.single,h.short,⟨σ,hσ,?_⟩,h.backward⟩
  intro R hR
  exact ⟨(hh' R hR).1.exceptional hcontrol hist hR b.pos.1 hl hprice h.single
    hcont hstart hw,hh' R hR⟩


variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem RecordedPathTests.ready (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) {β : ℝ} {a : Seed.Plan β} (m : Method a.setup)
    (g : Alarm.Family m) (hh : 103 < m.H) (hb : 0 < B) (hδ : a.δ ≤ β)
    (hu : β ≤ 1/100000000) (hT : TalentiSharpSobolev4) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, massPrice φ B R < J ∧
      ∀ᶠ N in atTop, ∀ z : Gauge W φ m B N, z.Works (J+1) R ∧
        1/Real.sqrt N ≤ β/256 := by
  filter_upwards [Gauge.uniform W φ m g hh hb hδ hu hT] with R hR
  obtain ⟨T,ht⟩ := eventually_atTop.mp hR
  filter_upwards [eventually_gt_atTop (massPrice φ B R),eventually_ge_atTop T]
    with J hJ h₁
  exact ⟨hJ,ht _ (h₁.trans (le_add_of_nonneg_right zero_le_one))⟩

end Critical.Trajectory.Chart

