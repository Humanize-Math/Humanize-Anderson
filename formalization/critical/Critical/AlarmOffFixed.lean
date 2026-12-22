import Critical.AlarmOffResult
import Critical.PathFixedWindow

/-! The estimates on both stopping ranges and the returns for the
same shot give the observations at one fixed clipping bound. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance alarmOffGuardInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 270000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {u β B C δ x : ℝ} {q : Chart} {s : Seed.Plan β} {m : Method s.setup}
  {i : Cutoff} {j : ℕ}


variable {d : LocalPlan (q.rate/2)} {p : Seed.Plan d.s.β} {n : Method p.setup}
  {mesh : q.RadialChoice d B p} {align : ℕ → Record.Box → Record.Box → ℝ}
  {scope : Alarm.Course (Space Ω) n → Prop} {R : ℝ}

theorem SurveyTests.guarded (h : q.SurveyTests φ W d B p n mesh align u) :
    q.guarded.SurveyTests φ W d B p n mesh align u := by
  obtain ⟨σ,hσ,hp⟩ := h.tests
  refine ⟨h.size,h.rate,h.small,h.massRate,h.power,h.upper,h.shooting,h.last,h.basis,h.high,
    h.single.guarded,h.short.guarded,σ,hσ,?_⟩
  intro R hr
  obtain ⟨s,ha,hb,hc,hd⟩ := hp R hr
  refine ⟨s,⟨ha.terminal,?_⟩,hb,hc.guarded h.single hr,hd⟩
  filter_upwards [ha.recorded] with j hj
  filter_upwards [hj] with i hi a h k hk
  dsimp only
  intro hv
  exact hi a h k hk hv.1

end Critical.Trajectory.Chart

namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance alarmOffFixedInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem SurveyTests.fixed (hw : q.SurveyTests φ W d B s m mesh align u)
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
  obtain ⟨f⟩ := hw.family
  obtain ⟨t,a',ht'⟩ := ht.survey (by norm_num) hb f hw.high hk hk' hm
  obtain ⟨w,z',hz'⟩ := hz.survey (by linarith only [hw.size]) hb f hw.high hk hk' hn
  have he := ((ha.local_scans ht' hz').scans.leaves hT hC hw.rate hw.small hw.power).exits hT
  have hh := he.contacts hB.exits hC hd f.moving h₀ hw.basis
  have hj := hw.joint hb
  exact ⟨⟨d,hp,hw.continuation hb,hh,hs,B,hB,
    ⟨s,m,hw.alarms,hj.approx hb⟩,hj.twoPaths,hw.expansion hb (hB.available s m hw.basis)⟩,rfl⟩

end Critical.Trajectory.Chart


