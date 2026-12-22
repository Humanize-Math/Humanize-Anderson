import Critical.PathFixedResult
import Critical.PathResidualResult

/-! The two scans, the short observation and the escape test all
refer to the same chart, at a single sufficiently large B. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 600000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (u : ℝ) (q : Chart) {B K C ρ : ℝ}
  (d : LocalPlan (q.rate/2)) (s : Seed.Plan d.s.β) (m : Method s.setup)
  (mesh : q.RadialChoice d B s)
  (align : ℕ → Record.Box → Record.Box → ℝ)
  {r : Contact.Rates} {a z : Method.TailRange}
variable {φ W u q d s m mesh align}


variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem OffTests.fixed (hw : q.OffTests φ W d B s m mesh align u)
    (hT : TalentiSharpSobolev4) (hp : 63 ≤ d.power) (hs : ρ ≤ q.rate)
    (hB : FixedRange φ W d q.L B) (h₀ : m.ReadyBasis φ (2+1) B)
    (hC : 0 < C) (hd : d.s.β ≤ 10*s.δ)
    (hk : 1 ≤ K) (hk' : 8*(10*s.setup.δ)*K < 1/100)
    (ht : Method.PeelControl W φ s m 2 B (Outer.threshold φ + 1) r a)
    (hz : Method.PeelControl W φ s m q.L B (Outer.threshold φ + 1) r z)
    (hm : Method.PrefixMode W φ s m 2 B (Outer.threshold φ + 1) K r)
    (hn : Method.PrefixMode W φ s m q.L B (Outer.threshold φ + 1) K r)
    (ha : q.ReturnPaths φ W u s m (q.trackDirections φ W d B s m mesh align) B C r) :
    ∃ h : q.FixedObservations φ W u ρ, h.d.s.β = d.s.β := by
  have hb := hB.positive
  have H := (hw.packed hb hT).window hb hT
  obtain ⟨f⟩ := H.family
  obtain ⟨t,a',ht'⟩ := ht.survey (by norm_num) hb f hw.high hk hk' hm
  obtain ⟨w,z',hz'⟩ := hz.survey (by linarith only [hw.size]) hb f hw.high hk hk' hn
  have he := ((ha.local_scans ht' hz').scans.leaves hT hC hw.rate hw.small hw.power).exits hT
  have hh := he.contacts hB.exits hC hd f.moving h₀ hw.basis
  have hj := H.joint hb hT
  exact ⟨⟨d,hp,H.continuation hb hT,hh,hs,B,hB,
    ⟨s,m,H.alarms hT,hj.approx hb⟩,hj.twoPaths,H.expansion hb hT (hB.available s m hw.basis)⟩,rfl⟩

end Critical.Trajectory.Chart
