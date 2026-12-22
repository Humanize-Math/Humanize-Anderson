import Critical.AlarmMountCaps
import Critical.AlarmPinLocal

/-! Physical path tests for a chart with the actual base records. The
endpoint budget can be enlarged after the signal tests have been applied. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance alarmMountMotionInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

structure MountedPathTests (B J : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup)
    (mesh : q.RadialChoice d B s) (align : ℕ → Record.Box → Record.Box → ℝ)
    (r : Contact.Rates) (b : MassBox φ) : Prop where
  massRate : 0 < q.massRate
  power : 0 < q.η
  upper : q.η < 1
  last : q.LastRecord d u
  single : q.SinglePath u
  short : q.PairedSpatial φ W u d B s m mesh
  tests : ∃ σ : ℝ, 0 < σ ∧ ∀ R : ℝ, 0 < R →
      let scope := Method.Half.Domain W φ m q.L B J (4*(2*b.B))
      q.Exceptional φ W B s m align u R (2*b.B) ∧
      q.OffSteps φ W d B s m mesh align u scope R ∧
      q.OffPairs φ W d B s m mesh align u scope R σ
  backward : ∃ C : ℝ, 0 < C ∧
    q.Backward φ W u s m (q.trackDirections φ W d B s m mesh align) B C r

variable {φ W u q d s m mesh align} {k : ℕ} {b : MassBox φ} {f : ∀ i, Option (Launch W i b)}
  {J : ℝ} {e : Method.TailRange}

variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem MountedPathTests.core (h : q.MountedPathTests φ W u d B J s m mesh align r b)
    (flow : q.Continues φ W u s m B J (r.height φ d.s.β J) k f)
    (center : Batch.Centers q φ W m B u (2*b.B) k)
    (hL : 0 < q.L) (hd : d.s.β ≤ 10*s.δ)
    (hseed : SeedRange φ (Seed.copy W 0) (d.s.β/2) q.L B)
    (hJ : Method.Half.threshold φ q.L B (3*b.B) < J)
    (hA : 4*(3*b.B) ≤ r.height φ (d.s.β/2) J)
    (hist : ∀ᶠ i in Cutoff.approach u, Nonempty ((q.plan i).History b (Seed.copy W 0) i))
    (hT : TalentiSharpSobolev4) (hB : FixedRange φ W d q.L B) (g : Alarm.Family m)
    (hk : 1 ≤ K) (hk' : 8*(10*s.setup.δ)*K < 1/100) (hm : 1 < (d.s.β/6)^(1/4:ℝ)*K)
    (hh : 103 < m.H) (hc : Alarm.OffBall.Clipping W φ (|m.badRate|+12) B)
    (hhalf : Method.PeelControl W φ s.half m.half q.L B J r e)
    (hj : b.M ≤ J) (hr : 0 < q.rate) (hs : 20*q.rate ≤ 1) (ha : m.ReadyBasis φ (q.L+1) B) :
    q.CorePathTests φ W u d B J s m mesh align r k f := by
  obtain ⟨σ,hσ,hh'⟩ := h.tests
  have hp := Method.Half.range hhalf hseed hd hA
  have y : Method.Tilt.Data W φ m q.L B J (4*(3*b.B)) r e (|m.badRate|+12) :=
    ⟨hd,hseed,hA,hhalf,
      hp.bounds (by linarith only [hL]) hB.positive g (by positivity) hc hT hh hk hk' hm⟩
  have ha' : 4*(2*b.B) < 4*(3*b.B) := by linarith only [b.pos.1]
  have hw := domain_rise (q := q) (W := W) (φ := φ) (m := m) (B := B) (J := J) ha'.le
  have hw' : ∀ R : ℝ, 0 < R →
      q.OffSteps φ W d B s m mesh align u (Method.Half.Domain W φ m q.L B J (4*(2*b.B))) R :=
    fun R hR => (hh' R hR).2.1
  have hc' := travel_control hL hr hs h.massRate h.power h.upper hist h.last ha h.single
    y.bounds hB.positive (fun R hR => (hw' R hR).mono hw)
  refine ⟨h.massRate,h.power,h.upper,flow,h.last,h.single,h.short.core hd,⟨σ,hσ,?_⟩,h.backward⟩
  intro R hR
  obtain ⟨hs,ht,hu⟩ := hh' R hR
  have hj' := (Method.Half.threshold_mono hL hB.positive
    (show 2*b.B ≤ 3*b.B by linarith only [b.pos.1])).trans_lt hJ
  have caps := hs.caps center hw' hc' y hL hR (mul_pos (by norm_num) b.pos.1) ha' hj' hJ hj
    hist hB.seeds h.single
  exact ⟨4*(3*b.B),hA,caps,ht.mono hw,hu.mono hw⟩

end Critical.Trajectory.Chart


